public import FormalSupport

extension LeanEnvironment {
    private enum RewriteMode {
        case instantiateBVar(replacement: Int)
        case abstractFVar(fvarID: Int)
        case substLevels([String: Int])
    }

    private enum RewriteFrame {
        case visit(Int, depth: Int)
        case buildApp(origID: Int, origFn: Int, origArg: Int)
        case buildLam(origID: Int, name: String, origDom: Int, origBody: Int, info: LeanExpr.BinderInfo)
        case buildForall(origID: Int, name: String, origDom: Int, origBody: Int, info: LeanExpr.BinderInfo)
        case buildLet(origID: Int, name: String, origTy: Int, origVal: Int, origBody: Int)
        case buildProj(origID: Int, typeName: String, index: Int, origStruct: Int)
    }

    /// Iteratively substitutes bound variable `bvar(0)` with `replacement` in `exprID` (zero recursion).
    ///
    /// O(1) no-op when `exprID` has no loose bound variables (`looseBVarRange == 0`).
    public mutating func instantiate(_ exprID: Int, with replacement: Int, budget: inout Budget) throws(LeanError)
        -> Int
    {
        if (meta(exprID) & Self.looseBVarMask) == 0 { return exprID }
        return try rewriteExpr(
            exprID,
            mode: .instantiateBVar(replacement: replacement),
            operation: "LeanEnvironment.instantiate",
            budget: &budget
        )
    }

    /// Iteratively replaces free variable `fvarID` with de Bruijn `bvar(depth)` when closing a binder.
    ///
    /// O(1) no-op when `exprID` contains no free variables (`!hasFVar`) and no loose bound variables.
    public mutating func abstractFVar(_ exprID: Int, fvarID: Int, budget: inout Budget) throws(LeanError) -> Int {
        let m = meta(exprID)
        if (m & Self.hasFVarBit) == 0 && (m & Self.looseBVarMask) == 0 { return exprID }
        return try rewriteExpr(
            exprID,
            mode: .abstractFVar(fvarID: fvarID),
            operation: "LeanEnvironment.abstractFVar",
            budget: &budget
        )
    }

    /// Iteratively substitutes universe parameters throughout `exprID`.
    ///
    /// O(1) no-op when `subst` is empty or `exprID` contains no universe parameters (`!hasLevelParam`).
    public mutating func instantiateExprLevels(
        _ exprID: Int,
        subst: [String: Int],
        budget: inout Budget
    ) throws(LeanError) -> Int {
        guard !subst.isEmpty, (meta(exprID) & Self.hasLevelParamBit) != 0 else { return exprID }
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
        var stack: [RewriteFrame] = []
        stack.reserveCapacity(16)
        stack.append(.visit(exprID, depth: 0))
        var results: [Int] = []
        results.reserveCapacity(16)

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
        let m = meta(id)
        switch mode {
            case .instantiateBVar:
                let lbr = m & Self.looseBVarMask
                if lbr != Self.looseBVarMask && Int(lbr) <= depth {
                    results.append(id)
                    return
                }
            case .abstractFVar(let target):
                if id == target {
                    results.append(try internExpr(.bvar(depth), budget: &budget))
                    return
                }
                let lbr = m & Self.looseBVarMask
                if (m & Self.hasFVarBit) == 0 && lbr != Self.looseBVarMask && Int(lbr) <= depth {
                    results.append(id)
                    return
                }
            case .substLevels:
                if (m & Self.hasLevelParamBit) == 0 {
                    results.append(id)
                    return
                }
        }

        switch try expr(id) {
            case .bvar(let idx):
                results.append(try rewriteBVar(id: id, idx: idx, depth: depth, mode: mode, budget: &budget))
            case .sort(let lvl):
                if case .substLevels(let subst) = mode {
                    let inst = try instantiateLevel(lvl, subst: subst, budget: &budget)
                    results.append(inst == lvl ? id : try internExpr(.sort(level: inst), budget: &budget))
                } else {
                    results.append(id)
                }
            case .const(let name, let lvls):
                if case .substLevels(let subst) = mode {
                    var changed = false
                    var newLevels: [Int] = []
                    newLevels.reserveCapacity(lvls.count)
                    for lvl in lvls {
                        let inst = try instantiateLevel(lvl, subst: subst, budget: &budget)
                        if inst != lvl { changed = true }
                        newLevels.append(inst)
                    }
                    results.append(
                        changed ? try internExpr(.const(name: name, levels: newLevels), budget: &budget) : id
                    )
                } else {
                    results.append(id)
                }
            case .app(let fn, let arg):
                stack.append(.buildApp(origID: id, origFn: fn, origArg: arg))
                stack.append(.visit(arg, depth: depth))
                stack.append(.visit(fn, depth: depth))
            case .lam(let name, let domain, let body, let info):
                stack.append(.buildLam(origID: id, name: name, origDom: domain, origBody: body, info: info))
                stack.append(.visit(body, depth: depth + 1))
                stack.append(.visit(domain, depth: depth))
            case .forallE(let name, let domain, let body, let info):
                stack.append(.buildForall(origID: id, name: name, origDom: domain, origBody: body, info: info))
                stack.append(.visit(body, depth: depth + 1))
                stack.append(.visit(domain, depth: depth))
            case .letE(let name, let type, let value, let body):
                stack.append(.buildLet(origID: id, name: name, origTy: type, origVal: value, origBody: body))
                stack.append(.visit(body, depth: depth + 1))
                stack.append(.visit(value, depth: depth))
                stack.append(.visit(type, depth: depth))
            case .proj(let typeName, let index, let structExpr):
                stack.append(.buildProj(origID: id, typeName: typeName, index: index, origStruct: structExpr))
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
            case .buildApp(let origID, let origFn, let origArg):
                guard let arg = results.popLast(), let fn = results.popLast() else {
                    throw .invalidIndex(kind: "expr", index: 0)
                }
                results.append(
                    (fn == origFn && arg == origArg) ? origID : try internExpr(.app(fn: fn, arg: arg), budget: &budget)
                )
            case .buildLam(let origID, let name, let origDom, let origBody, let info):
                guard let body = results.popLast(), let domain = results.popLast() else {
                    throw .invalidIndex(kind: "expr", index: 0)
                }
                results.append(
                    (domain == origDom && body == origBody)
                        ? origID
                        : try internExpr(.lam(name: name, domain: domain, body: body, info: info), budget: &budget)
                )
            case .buildForall(let origID, let name, let origDom, let origBody, let info):
                guard let body = results.popLast(), let domain = results.popLast() else {
                    throw .invalidIndex(kind: "expr", index: 0)
                }
                results.append(
                    (domain == origDom && body == origBody)
                        ? origID
                        : try internExpr(.forallE(name: name, domain: domain, body: body, info: info), budget: &budget)
                )
            case .buildLet(let origID, let name, let origTy, let origVal, let origBody):
                guard let body = results.popLast(), let value = results.popLast(), let type = results.popLast() else {
                    throw .invalidIndex(kind: "expr", index: 0)
                }
                results.append(
                    (type == origTy && value == origVal && body == origBody)
                        ? origID
                        : try internExpr(.letE(name: name, type: type, value: value, body: body), budget: &budget)
                )
            case .buildProj(let origID, let typeName, let index, let origStruct):
                guard let s = results.popLast() else { throw .invalidIndex(kind: "expr", index: 0) }
                results.append(
                    s == origStruct
                        ? origID
                        : try internExpr(.proj(typeName: typeName, index: index, structExpr: s), budget: &budget)
                )
        }
    }
}
