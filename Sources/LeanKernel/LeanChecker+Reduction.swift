internal import FormalSupport

extension LeanChecker {
    private enum AbstractFrame {
        case visit(Int, depth: Int)
        case buildApp
        case buildLam(String, LeanExpr.BinderInfo)
        case buildForall(String, LeanExpr.BinderInfo)
        case buildLet(String)
    }

    /// Iteratively reduces `exprID` to weak head normal form (β, ζ, and transparent δ reduction).
    public mutating func whnf(_ exprID: Int) throws(LeanError) -> Int {
        var current = exprID
        var args: [Int] = []

        while true {
            do {
                try budget.consumeSteps(operation: "LeanChecker.whnf")
                try budget.checkDepth(args.count, operation: "LeanChecker.whnf")
            } catch { throw .limit(error) }
            switch try env.expr(current) {
                case .app(let fn, let arg):
                    args.append(arg)
                    current = fn
                case .lam(_, _, let body, _):
                    guard let arg = args.popLast() else {
                        return current
                    }
                    current = try env.instantiate(body, with: arg, budget: &budget)
                case .letE(_, _, let value, let body):
                    current = try env.instantiate(body, with: value, budget: &budget)
                case .const(let name, let lvls):
                    guard case .definition(_, let params, _, let value) = env.declarations[name],
                        params.count == lvls.count
                    else {
                        return try rebuildApp(head: current, reversedArgs: args)
                    }
                    var subst: [String: Int] = [:]
                    for (param, lvl) in zip(params, lvls) { subst[param] = lvl }
                    current = try env.instantiateExprLevels(value, subst: subst, budget: &budget)
                case .bvar, .fvar, .sort, .forallE, .litNat, .litStr:
                    return try rebuildApp(head: current, reversedArgs: args)
            }
        }
    }

    private mutating func rebuildApp(head: Int, reversedArgs: [Int]) throws(LeanError) -> Int {
        var out = head
        for arg in reversedArgs.reversed() {
            out = try env.internExpr(.app(fn: out, arg: arg), budget: &budget)
        }
        return out
    }

    /// Iteratively checks definitional equality of two expressions (β/ζ/δ, universe equivalence,
    /// structural congruence, and η-conversion).
    public mutating func isDefEq(_ lhsID: Int, _ rhsID: Int) throws(LeanError) -> Bool {
        var worklist: [(Int, Int)] = [(lhsID, rhsID)]

        while let (rawA, rawB) = worklist.popLast() {
            do {
                try budget.consumeSteps(operation: "LeanChecker.isDefEq")
                try budget.checkDepth(worklist.count, operation: "LeanChecker.isDefEq")
            } catch { throw .limit(error) }
            if rawA == rawB { continue }
            let a = try whnf(rawA)
            let b = try whnf(rawB)
            if a == b { continue }
            if try !stepDefEq(a, b, worklist: &worklist) { return false }
        }
        return true
    }

    private mutating func stepDefEq(_ a: Int, _ b: Int, worklist: inout [(Int, Int)]) throws(LeanError) -> Bool {
        switch (try env.expr(a), try env.expr(b)) {
            case (.bvar(let i), .bvar(let j)):
                return i == j
            case (.fvar(let i, _, _), .fvar(let j, _, _)):
                return i == j
            case (.sort(let u), .sort(let v)):
                return try env.isLevelEquiv(u, v, budget: &budget)
            case (.const(let n1, let l1), .const(let n2, let l2)):
                guard n1 == n2, l1.count == l2.count else { return false }
                for (u, v) in zip(l1, l2) where try !env.isLevelEquiv(u, v, budget: &budget) {
                    return false
                }
                return true
            case (.app(let f1, let a1), .app(let f2, let a2)):
                worklist.append((a1, a2))
                worklist.append((f1, f2))
                return true
            case (.lam(let name, let d1, let b1, _), .lam(_, let d2, let b2, _)),
                (.forallE(let name, let d1, let b1, _), .forallE(_, let d2, let b2, _)):
                let fvar = try env.freshFVar(name: name, type: d1, budget: &budget)
                worklist.append(
                    (
                        try env.instantiate(b1, with: fvar, budget: &budget),
                        try env.instantiate(b2, with: fvar, budget: &budget)
                    )
                )
                worklist.append((d1, d2))
                return true
            case (.lam(let name, let dom, let body, _), _):
                let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
                let openBody = try env.instantiate(body, with: fvar, budget: &budget)
                worklist.append((openBody, try env.internExpr(.app(fn: b, arg: fvar), budget: &budget)))
                return true
            case (_, .lam(let name, let dom, let body, _)):
                let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
                let openBody = try env.instantiate(body, with: fvar, budget: &budget)
                worklist.append((try env.internExpr(.app(fn: a, arg: fvar), budget: &budget), openBody))
                return true
            case (.litNat(let n1), .litNat(let n2)):
                return n1 == n2
            case (.litStr(let s1), .litStr(let s2)):
                return s1 == s2
            default:
                return false
        }
    }

    /// Iteratively replaces free variable `fvarID` with de Bruijn `bvar(depth)` when closing a binder.
    mutating func abstractFVar(_ exprID: Int, fvarID: Int) throws(LeanError) -> Int {
        var stack: [AbstractFrame] = [.visit(exprID, depth: 0)]
        var results: [Int] = []
        while let frame = stack.popLast() {
            do {
                try budget.consumeSteps(operation: "LeanChecker.abstractFVar")
                try budget.checkDepth(stack.count, operation: "LeanChecker.abstractFVar")
            } catch { throw .limit(error) }
            try stepAbstract(frame, fvarID: fvarID, stack: &stack, results: &results)
        }
        guard let out = results.last else { throw .invalidIndex(kind: "abstract", index: exprID) }
        return out
    }

    private mutating func stepAbstract(
        _ frame: AbstractFrame,
        fvarID: Int,
        stack: inout [AbstractFrame],
        results: inout [Int]
    ) throws(LeanError) {
        switch frame {
            case .visit(let id, let depth):
                if id == fvarID {
                    results.append(try env.internExpr(.bvar(depth), budget: &budget))
                    return
                }
                switch try env.expr(id) {
                    case .bvar(let idx):
                        results.append(idx >= depth ? try env.internExpr(.bvar(idx + 1), budget: &budget) : id)
                    case .app(let fn, let arg):
                        stack.append(.buildApp)
                        stack.append(.visit(arg, depth: depth))
                        stack.append(.visit(fn, depth: depth))
                    case .lam(let name, let domain, let body, let info):
                        stack.append(.buildLam(name, info))
                        stack.append(.visit(body, depth: depth + 1))
                        stack.append(.visit(domain, depth: depth))
                    case .forallE(let name, let domain, let body, let info):
                        stack.append(.buildForall(name, info))
                        stack.append(.visit(body, depth: depth + 1))
                        stack.append(.visit(domain, depth: depth))
                    case .letE(let name, let type, let value, let body):
                        stack.append(.buildLet(name))
                        stack.append(.visit(body, depth: depth + 1))
                        stack.append(.visit(value, depth: depth))
                        stack.append(.visit(type, depth: depth))
                    case .fvar, .sort, .const, .litNat, .litStr:
                        results.append(id)
                }
            case .buildApp:
                guard let arg = results.popLast(), let fn = results.popLast() else {
                    throw .invalidIndex(kind: "abstract", index: 0)
                }
                results.append(try env.internExpr(.app(fn: fn, arg: arg), budget: &budget))
            case .buildLam(let name, let info):
                guard let body = results.popLast(), let domain = results.popLast() else {
                    throw .invalidIndex(kind: "abstract", index: 0)
                }
                results.append(
                    try env.internExpr(.lam(name: name, domain: domain, body: body, info: info), budget: &budget)
                )
            case .buildForall(let name, let info):
                guard let body = results.popLast(), let domain = results.popLast() else {
                    throw .invalidIndex(kind: "abstract", index: 0)
                }
                results.append(
                    try env.internExpr(.forallE(name: name, domain: domain, body: body, info: info), budget: &budget)
                )
            case .buildLet(let name):
                guard let body = results.popLast(), let value = results.popLast(), let type = results.popLast() else {
                    throw .invalidIndex(kind: "abstract", index: 0)
                }
                results.append(
                    try env.internExpr(.letE(name: name, type: type, value: value, body: body), budget: &budget)
                )
        }
    }
}
