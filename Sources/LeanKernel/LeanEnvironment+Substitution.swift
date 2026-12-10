public import FormalSupport

extension LeanEnvironment {
    private enum RewriteFrame {
        case visit(Int, depth: Int)
        case buildApp
        case buildLam(String, LeanExpr.BinderInfo)
        case buildForall(String, LeanExpr.BinderInfo)
        case buildLet(String)
    }

    /// Iteratively substitutes bound variable `bvar(0)` with `replacement` in `exprID` (no recursion).
    public mutating func instantiate(
        _ exprID: Int,
        with replacement: Int,
        budget: inout Budget
    ) throws(LeanError) -> Int {
        var stack: [RewriteFrame] = [.visit(exprID, depth: 0)]
        var results: [Int] = []
        while let frame = stack.popLast() {
            do {
                try budget.consumeSteps(operation: "LeanEnvironment.instantiate")
                try budget.checkDepth(stack.count, operation: "LeanEnvironment.instantiate")
            } catch { throw .limit(error) }
            switch frame {
                case .visit(let id, let depth):
                    try pushInstantiate(
                        id,
                        depth: depth,
                        replacement: replacement,
                        stack: &stack,
                        results: &results,
                        budget: &budget
                    )
                default:
                    try applyRebuild(frame, results: &results, budget: &budget)
            }
        }
        guard let out = results.last else { throw .invalidIndex(kind: "expr", index: exprID) }
        return out
    }

    /// Iteratively substitutes universe parameters throughout `exprID`.
    public mutating func instantiateExprLevels(
        _ exprID: Int,
        subst: [String: Int],
        budget: inout Budget
    ) throws(LeanError) -> Int {
        guard !subst.isEmpty else { return exprID }
        var stack: [RewriteFrame] = [.visit(exprID, depth: 0)]
        var results: [Int] = []
        while let frame = stack.popLast() {
            do {
                try budget.consumeSteps(operation: "LeanEnvironment.instantiateExprLevels")
                try budget.checkDepth(stack.count, operation: "LeanEnvironment.instantiateExprLevels")
            } catch { throw .limit(error) }
            switch frame {
                case .visit(let id, _):
                    try pushLevelSubst(id, subst: subst, stack: &stack, results: &results, budget: &budget)
                default:
                    try applyRebuild(frame, results: &results, budget: &budget)
            }
        }
        guard let out = results.last else { throw .invalidIndex(kind: "expr", index: exprID) }
        return out
    }

    private mutating func pushInstantiate(
        _ id: Int,
        depth: Int,
        replacement: Int,
        stack: inout [RewriteFrame],
        results: inout [Int],
        budget: inout Budget
    ) throws(LeanError) {
        switch try expr(id) {
            case .bvar(let idx):
                if idx == depth {
                    results.append(replacement)
                } else if idx > depth {
                    results.append(try internExpr(.bvar(idx - 1), budget: &budget))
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
            case .fvar, .sort, .const, .litNat, .litStr:
                results.append(id)
        }
    }

    private mutating func pushLevelSubst(
        _ id: Int,
        subst: [String: Int],
        stack: inout [RewriteFrame],
        results: inout [Int],
        budget: inout Budget
    ) throws(LeanError) {
        switch try expr(id) {
            case .sort(let lvl):
                let inst = try instantiateLevel(lvl, subst: subst, budget: &budget)
                results.append(try internExpr(.sort(level: inst), budget: &budget))
            case .const(let name, let lvls):
                var newLevels: [Int] = []
                newLevels.reserveCapacity(lvls.count)
                for lvl in lvls { newLevels.append(try instantiateLevel(lvl, subst: subst, budget: &budget)) }
                results.append(try internExpr(.const(name: name, levels: newLevels), budget: &budget))
            case .app(let fn, let arg):
                stack.append(.buildApp)
                stack.append(.visit(arg, depth: 0))
                stack.append(.visit(fn, depth: 0))
            case .lam(let name, let domain, let body, let info):
                stack.append(.buildLam(name, info))
                stack.append(.visit(body, depth: 0))
                stack.append(.visit(domain, depth: 0))
            case .forallE(let name, let domain, let body, let info):
                stack.append(.buildForall(name, info))
                stack.append(.visit(body, depth: 0))
                stack.append(.visit(domain, depth: 0))
            case .letE(let name, let type, let value, let body):
                stack.append(.buildLet(name))
                stack.append(.visit(body, depth: 0))
                stack.append(.visit(value, depth: 0))
                stack.append(.visit(type, depth: 0))
            case .bvar, .fvar, .litNat, .litStr:
                results.append(id)
        }
    }

    private mutating func applyRebuild(
        _ frame: RewriteFrame,
        results: inout [Int],
        budget: inout Budget
    ) throws(LeanError) {
        switch frame {
            case .visit:
                break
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
        }
    }
}
