public import FormalSupport

extension LeanEnvironment {
    private enum RewriteMode {
        case instantiateBVar(replacement: Int)
        case abstractFVar(fvarID: Int)
        case substLevels([String: Int])
    }

    private enum RewriteFrame {
        case visit(Int, depth: Int)
        case buildApp
        case buildLam(String, LeanExpr.BinderInfo)
        case buildForall(String, LeanExpr.BinderInfo)
        case buildLet(String)
        case buildProj(String, Int)
    }

    /// Iteratively substitutes bound variable `bvar(0)` with `replacement` in `exprID` (zero recursion).
    public mutating func instantiate(_ exprID: Int, with replacement: Int, budget: inout Budget) throws(LeanError)
        -> Int
    {
        try rewriteExpr(
            exprID,
            mode: .instantiateBVar(replacement: replacement),
            operation: "LeanEnvironment.instantiate",
            budget: &budget
        )
    }

    /// Iteratively replaces free variable `fvarID` with de Bruijn `bvar(depth)` when closing a binder.
    public mutating func abstractFVar(_ exprID: Int, fvarID: Int, budget: inout Budget) throws(LeanError) -> Int {
        try rewriteExpr(
            exprID,
            mode: .abstractFVar(fvarID: fvarID),
            operation: "LeanEnvironment.abstractFVar",
            budget: &budget
        )
    }

    /// Iteratively substitutes universe parameters throughout `exprID`.
    public mutating func instantiateExprLevels(
        _ exprID: Int,
        subst: [String: Int],
        budget: inout Budget
    ) throws(LeanError) -> Int {
        guard !subst.isEmpty else { return exprID }
        return try rewriteExpr(
            exprID,
            mode: .substLevels(subst),
            operation: "LeanEnvironment.instantiateExprLevels",
            budget: &budget
        )
    }

    private mutating func rewriteExpr(
        _ exprID: Int,
        mode: RewriteMode,
        operation: String,
        budget: inout Budget
    ) throws(LeanError) -> Int {
        var stack: [RewriteFrame] = [.visit(exprID, depth: 0)]
        var results: [Int] = []
        while let frame = stack.popLast() {
            do {
                try budget.consumeSteps(operation: operation)
                try budget.checkDepth(stack.count, operation: operation)
            } catch { throw .limit(error) }
            switch frame {
                case .visit(let id, let depth):
                    try pushRewrite(id, depth: depth, mode: mode, stack: &stack, results: &results, budget: &budget)
                default:
                    try rebuildRewrite(frame, results: &results, budget: &budget)
            }
        }
        guard let out = results.last else { throw .invalidIndex(kind: "expr", index: exprID) }
        return out
    }

    private mutating func pushRewrite(
        _ id: Int,
        depth: Int,
        mode: RewriteMode,
        stack: inout [RewriteFrame],
        results: inout [Int],
        budget: inout Budget
    ) throws(LeanError) {
        if case .abstractFVar(let target) = mode, id == target {
            results.append(try internExpr(.bvar(depth), budget: &budget))
            return
        }
        switch try expr(id) {
            case .bvar(let idx):
                results.append(try rewriteBVar(id: id, idx: idx, depth: depth, mode: mode, budget: &budget))
            case .sort(let lvl):
                if case .substLevels(let subst) = mode {
                    let inst = try instantiateLevel(lvl, subst: subst, budget: &budget)
                    results.append(try internExpr(.sort(level: inst), budget: &budget))
                } else {
                    results.append(id)
                }
            case .const(let name, let lvls):
                if case .substLevels(let subst) = mode {
                    var newLevels: [Int] = []
                    newLevels.reserveCapacity(lvls.count)
                    for lvl in lvls { newLevels.append(try instantiateLevel(lvl, subst: subst, budget: &budget)) }
                    results.append(try internExpr(.const(name: name, levels: newLevels), budget: &budget))
                } else {
                    results.append(id)
                }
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
            case .proj(let typeName, let index, let structExpr):
                stack.append(.buildProj(typeName, index))
                stack.append(.visit(structExpr, depth: depth))
            case .fvar, .litNat, .litStr:
                results.append(id)
        }
    }

    private mutating func rewriteBVar(
        id: Int,
        idx: Int,
        depth: Int,
        mode: RewriteMode,
        budget: inout Budget
    ) throws(LeanError) -> Int {
        switch mode {
            case .instantiateBVar(let replacement):
                if idx == depth { return replacement }
                return idx > depth ? try internExpr(.bvar(idx - 1), budget: &budget) : id
            case .abstractFVar:
                return idx >= depth ? try internExpr(.bvar(idx + 1), budget: &budget) : id
            case .substLevels:
                return id
        }
    }

    private mutating func rebuildRewrite(
        _ frame: RewriteFrame,
        results: inout [Int],
        budget: inout Budget
    ) throws(LeanError) {
        switch frame {
            case .visit: break
            case .buildApp:
                guard let arg = results.popLast(), let fn = results.popLast() else {
                    throw .invalidIndex(kind: "expr", index: 0)
                }
                results.append(try internExpr(.app(fn: fn, arg: arg), budget: &budget))
            case .buildLam(let name, let info):
                guard let body = results.popLast(), let domain = results.popLast() else {
                    throw .invalidIndex(kind: "expr", index: 0)
                }
                results.append(
                    try internExpr(.lam(name: name, domain: domain, body: body, info: info), budget: &budget)
                )
            case .buildForall(let name, let info):
                guard let body = results.popLast(), let domain = results.popLast() else {
                    throw .invalidIndex(kind: "expr", index: 0)
                }
                results.append(
                    try internExpr(.forallE(name: name, domain: domain, body: body, info: info), budget: &budget)
                )
            case .buildLet(let name):
                guard let body = results.popLast(), let value = results.popLast(), let type = results.popLast() else {
                    throw .invalidIndex(kind: "expr", index: 0)
                }
                results.append(try internExpr(.letE(name: name, type: type, value: value, body: body), budget: &budget))
            case .buildProj(let typeName, let index):
                guard let s = results.popLast() else { throw .invalidIndex(kind: "expr", index: 0) }
                results.append(try internExpr(.proj(typeName: typeName, index: index, structExpr: s), budget: &budget))
        }
    }
}
