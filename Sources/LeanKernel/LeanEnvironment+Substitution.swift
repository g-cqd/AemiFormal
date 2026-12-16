public import FormalSupport

extension LeanEnvironment {
    private enum RewriteMode {
        case instantiateBVar(replacement: Int)
        case abstractFVar(fvarID: Int)
        case substLevels([LeanExactName: Int])
    }

    enum RewriteFrame {
        case visit(Int, depth: Int)
        case buildApp(origID: Int, depth: Int, origFn: Int, origArg: Int)
        case buildLam(origID: Int, depth: Int, name: String, origDom: Int, origBody: Int, info: LeanExpr.BinderInfo)
        case buildForall(origID: Int, depth: Int, name: String, origDom: Int, origBody: Int, info: LeanExpr.BinderInfo)
        case buildLet(origID: Int, depth: Int, name: String, origTy: Int, origVal: Int, origBody: Int)
        case buildProj(origID: Int, depth: Int, typeName: String, index: Int, origStruct: Int)
    }

    private struct RewriteState {
        var stack: [RewriteFrame] = []
        var results: [Int] = []
        var memo: [UInt64: Int]?
    }

    /// Iteratively substitutes bound variable `bvar(0)` with `replacement` in `exprID` (zero recursion).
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

    /// Iteratively substitutes universe parameters throughout `exprID` with lazy `O(N)` DAG memoization.
    public mutating func instantiateExprLevels(
        _ exprID: Int,
        subst: [String: Int],
        budget: inout Budget
    ) throws(LeanError) -> Int {
        guard !subst.isEmpty, (meta(exprID) & Self.hasLevelParamBit) != 0 else { return exprID }
        var exact: [LeanExactName: Int] = [:]
        exact.reserveCapacity(subst.count)
        for (k, v) in subst { exact[LeanExactName(k)] = v }
        return try instantiateExprLevelsExact(exprID, subst: exact, budget: &budget)
    }

    mutating func instantiateExprLevelsExact(
        _ exprID: Int,
        subst: [LeanExactName: Int],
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

    @inline(__always)
    static func rewriteMemoKey(id: Int, depth: Int) -> UInt64 {
        (UInt64(bitPattern: Int64(id)) << 16) ^ UInt64(depth & 0xFFFF)
    }

    private mutating func rewriteExpr(
        _ exprID: Int,
        mode: RewriteMode,
        operation: String,
        budget: inout Budget
    ) throws(LeanError) -> Int {
        var state = RewriteState()
        state.stack.reserveCapacity(16)
        state.results.reserveCapacity(16)
        state.stack.append(.visit(exprID, depth: 0))
        var steps = 0

        while let frame = state.stack.popLast() {
            steps += 1
            if steps == 32 && state.memo == nil { state.memo = [:] }
            do {
                try budget.consumeSteps(operation: operation)
                try budget.checkDepth(state.stack.count, operation: operation)
            } catch { throw .limit(error) }
            switch frame {
                case .visit(let id, let depth):
                    if let cached = state.memo?[Self.rewriteMemoKey(id: id, depth: depth)] {
                        state.results.append(cached)
                    } else {
                        try pushRewrite(id, depth: depth, mode: mode, state: &state, budget: &budget)
                    }
                default:
                    try rebuildRewrite(frame, results: &state.results, memo: &state.memo, budget: &budget)
            }
        }
        guard let out = state.results.last else { throw .invalidIndex(kind: "expr", index: exprID) }
        return out
    }

    private mutating func canSkipRewrite(
        _ id: Int,
        depth: Int,
        mode: RewriteMode,
        state: inout RewriteState,
        budget: inout Budget
    ) throws(LeanError) -> Bool {
        let m = meta(id)
        switch mode {
            case .instantiateBVar:
                let lbr = m & Self.looseBVarMask
                if lbr != Self.looseBVarMask && Int(lbr) <= depth {
                    state.results.append(id)
                    return true
                }
            case .abstractFVar(let target):
                if id == target {
                    let out = try internExpr(.bvar(depth), budget: &budget)
                    state.memo?[Self.rewriteMemoKey(id: id, depth: depth)] = out
                    state.results.append(out)
                    return true
                }
                let lbr = m & Self.looseBVarMask
                if (m & Self.hasFVarBit) == 0 && lbr != Self.looseBVarMask && Int(lbr) <= depth {
                    state.results.append(id)
                    return true
                }
            case .substLevels:
                if (m & Self.hasLevelParamBit) == 0 {
                    state.results.append(id)
                    return true
                }
        }
        return false
    }

    private mutating func pushRewrite(
        _ id: Int,
        depth: Int,
        mode: RewriteMode,
        state: inout RewriteState,
        budget: inout Budget
    ) throws(LeanError) {
        if try canSkipRewrite(id, depth: depth, mode: mode, state: &state, budget: &budget) { return }
        let key = Self.rewriteMemoKey(id: id, depth: depth)
        switch try expr(id) {
            case .bvar(let idx):
                let out = try rewriteBVar(id: id, idx: idx, depth: depth, mode: mode, budget: &budget)
                state.memo?[key] = out
                state.results.append(out)
            case .sort(let lvl):
                if case .substLevels(let subst) = mode {
                    let inst = try instantiateLevelExact(lvl, subst: subst, budget: &budget)
                    let out = inst == lvl ? id : try internExpr(.sort(level: inst), budget: &budget)
                    state.memo?[key] = out
                    state.results.append(out)
                } else {
                    state.results.append(id)
                }
            case .const(let name, let lvls):
                if case .substLevels(let subst) = mode {
                    var changed = false
                    var newLevels: [Int] = []
                    newLevels.reserveCapacity(lvls.count)
                    for lvl in lvls {
                        let inst = try instantiateLevelExact(lvl, subst: subst, budget: &budget)
                        if inst != lvl { changed = true }
                        newLevels.append(inst)
                    }
                    let out = changed ? try internExpr(.const(name: name, levels: newLevels), budget: &budget) : id
                    state.memo?[key] = out
                    state.results.append(out)
                } else {
                    state.results.append(id)
                }
            case .app(let fn, let arg):
                state.stack.append(.buildApp(origID: id, depth: depth, origFn: fn, origArg: arg))
                state.stack.append(.visit(arg, depth: depth))
                state.stack.append(.visit(fn, depth: depth))
            case .lam(let name, let domain, let body, let info):
                state.stack.append(
                    .buildLam(origID: id, depth: depth, name: name, origDom: domain, origBody: body, info: info)
                )
                state.stack.append(.visit(body, depth: depth + 1))
                state.stack.append(.visit(domain, depth: depth))
            case .forallE(let name, let domain, let body, let info):
                state.stack.append(
                    .buildForall(origID: id, depth: depth, name: name, origDom: domain, origBody: body, info: info)
                )
                state.stack.append(.visit(body, depth: depth + 1))
                state.stack.append(.visit(domain, depth: depth))
            case .letE(let name, let type, let value, let body):
                state.stack.append(
                    .buildLet(origID: id, depth: depth, name: name, origTy: type, origVal: value, origBody: body)
                )
                state.stack.append(.visit(body, depth: depth + 1))
                state.stack.append(.visit(value, depth: depth))
                state.stack.append(.visit(type, depth: depth))
            case .proj(let typeName, let index, let structExpr):
                state.stack.append(
                    .buildProj(origID: id, depth: depth, typeName: typeName, index: index, origStruct: structExpr)
                )
                state.stack.append(.visit(structExpr, depth: depth))
            case .fvar, .litNat, .litStr:
                state.results.append(id)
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
}
