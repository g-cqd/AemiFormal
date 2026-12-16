internal import FormalSupport

extension LeanChecker {
    enum WhnfCont {
        case proj(typeName: String, fieldIndex: Int, savedArgs: [Int])
        case recursor(info: LeanDeclaration.RecursorInfo, levels: [Int], forwardArgs: [Int], majorIdx: Int)
        case quotLift(levels: [Int], forwardArgs: [Int])
        case natSucc(savedArgs: [Int])
        case natBinLhs(name: String, rhs: Int, savedArgs: [Int])
        case natBinRhs(name: String, lhsRaw: Int, lhsVal: BigNat, savedArgs: [Int])
    }

    /// Iteratively reduces `exprID` to weak head normal form: β, ζ, δ, structure projection, `Nat`/`Quot.lift`, and ι-reduction.
    public mutating func whnf(_ exprID: Int) throws(LeanError) -> Int {
        if let cached = whnfCache[exprID] { return cached }
        let reduced = try whnfUncached(exprID, unfoldDefs: true)
        whnfCache[exprID] = reduced
        return reduced
    }

    /// Core WHNF (β, ζ, ι, proj, quot, nat) WITHOUT δ-unfolding definitions — used by lazy-delta `isDefEq`.
    public mutating func whnfCore(_ exprID: Int) throws(LeanError) -> Int {
        if let cached = whnfCoreCache[exprID] { return cached }
        let reduced = try whnfUncached(exprID, unfoldDefs: false)
        whnfCoreCache[exprID] = reduced
        return reduced
    }

    /// Unfolds the head `.definition` of `exprID` by a single δ step, preserving any applied arguments.
    mutating func unfoldDefinitionStep(_ exprID: Int) throws(LeanError) -> Int? {
        let (head, args) = try collectAppSpine(exprID)
        guard case .const(let name, let lvls) = try env.expr(head),
            case .definition(_, let params, _, let value) = env.fastDecl(forExpr: head, name: name),
            params.count == lvls.count
        else { return nil }
        let unfoldedHead = try instantiateDecl(value, params: params, levels: lvls)
        return try rebuildApp(head: unfoldedHead, reversedArgs: Array(args.reversed()))
    }

    struct DeltaHeadInfo {
        let name: String
        let levels: [Int]
        let args: [Int]
        let height: Int32
    }

    /// Returns the head `.definition`'s reducibility height if `exprID` is δ-unfoldable (`nil` otherwise).
    func deltaHeadInfo(_ exprID: Int) throws(LeanError) -> DeltaHeadInfo? {
        let (head, args) = try collectAppSpine(exprID)
        guard case .const(let name, let lvls) = try env.expr(head),
            let (decl, height) = env.fastDeclAndHeight(forExpr: head, name: name),
            case .definition(_, let params, _, _) = decl,
            params.count == lvls.count
        else { return nil }
        return DeltaHeadInfo(name: name, levels: lvls, args: args, height: height)
    }

    private mutating func whnfUncached(_ exprID: Int, unfoldDefs: Bool) throws(LeanError) -> Int {
        var current = exprID
        var args: [Int] = []
        var conts: [WhnfCont] = []

        while true {
            do {
                try budget.consumeSteps(operation: "LeanChecker.whnf")
                try budget.checkDepth(args.count + conts.count, operation: "LeanChecker.whnf")
            } catch { throw .limit(error) }

            switch try env.expr(current) {
                case .app(let fn, let arg):
                    args.append(arg)
                    current = fn
                    continue
                case .lam(_, _, let body, _):
                    if let arg = args.popLast() {
                        current = try env.instantiate(body, with: arg, budget: &budget)
                        continue
                    }
                case .letE(_, _, let value, let body):
                    current = try env.instantiate(body, with: value, budget: &budget)
                    continue
                case .proj(let typeName, let fieldIdx, let structExpr):
                    conts.append(.proj(typeName: typeName, fieldIndex: fieldIdx, savedArgs: args))
                    args = []
                    current = structExpr
                    continue
                case .const(let name, let lvls):
                    if try stepConstWhnf(
                        name: name,
                        levels: lvls,
                        unfoldDefs: unfoldDefs,
                        current: &current,
                        args: &args,
                        conts: &conts
                    ) {
                        continue
                    }
                case .bvar, .fvar, .sort, .forallE, .litNat, .litStr:
                    break
            }

            var headNormal = try rebuildApp(head: current, reversedArgs: args)
            guard let next = try unwindWhnfConts(&conts, unfoldDefs: unfoldDefs, headNormal: &headNormal) else {
                return headNormal
            }
            current = next.current
            args = next.args
        }
    }

    private mutating func stepConstWhnf(
        name: String,
        levels: [Int],
        unfoldDefs: Bool,
        current: inout Int,
        args: inout [Int],
        conts: inout [WhnfCont]
    ) throws(LeanError) -> Bool {
        if name == "Quot.lift", args.count >= 6 {
            let forward = Array(args.reversed())
            conts.append(.quotLift(levels: levels, forwardArgs: forward))
            args = []
            current = forward[5]
            return true
        }
        if name == "Nat.succ", let arg = args.popLast() {
            if case .constructor(let c) = env.declaration("Nat.succ"), c.inductiveName == "Nat" {
                try validateCanonicalNat()
                conts.append(.natSucc(savedArgs: args))
                args = []
                current = arg
                return true
            }
            args.append(arg)
        }
        if Self.isBinaryNatOp(name), args.count >= 2, try canAccelerateNatOp(name) {
            let lhs = args.removeLast()
            let rhs = args.removeLast()
            conts.append(.natBinLhs(name: name, rhs: rhs, savedArgs: args))
            args = []
            current = lhs
            return true
        }
        let resolvedDecl = env.fastDecl(forExpr: current, name: name)
        if unfoldDefs, case .definition(_, let params, _, let value) = resolvedDecl,
            params.count == levels.count
        {
            current = try instantiateDecl(value, params: params, levels: levels)
            return true
        }
        if case .recursor(let info) = resolvedDecl {
            let majorIdx = info.numParams + info.numMotives + info.numMinors + info.numIndices
            if args.count > majorIdx {
                let forward = Array(args.reversed())
                conts.append(.recursor(info: info, levels: levels, forwardArgs: forward, majorIdx: majorIdx))
                args = []
                current = forward[majorIdx]
                return true
            }
        }
        return false
    }

    mutating func unfoldNatDef(
        name: String,
        lhs: Int,
        rhs: Int,
        savedArgs: [Int]
    ) throws(LeanError) -> (current: Int, args: [Int])? {
        guard case .definition(_, let params, _, let value) = env.declaration(name), params.isEmpty else {
            return nil
        }
        return (value, savedArgs + [rhs, lhs])
    }

    func buildLevelSubst(params: [String], levels: [Int]) -> [LeanExactName: Int] {
        var subst: [LeanExactName: Int] = [:]
        subst.reserveCapacity(params.count)
        for (p, l) in zip(params, levels) { subst[LeanExactName(p)] = l }
        return subst
    }

    mutating func instantiateDecl(_ exprID: Int, params: [String], levels: [Int]) throws(LeanError) -> Int {
        guard !params.isEmpty, (env.meta(exprID) & LeanEnvironment.hasLevelParamBit) != 0 else { return exprID }
        var allIdentity = true
        for (p, l) in zip(params, levels) {
            if case .param(let name) = try env.level(l), leanExactStringEquals(name, p) { continue }
            allIdentity = false
            break
        }
        if allIdentity { return exprID }
        return try env.instantiateExprLevelsExact(
            exprID,
            subst: buildLevelSubst(params: params, levels: levels),
            budget: &budget
        )
    }

    func collectAppSpine(_ exprID: Int) throws(LeanError) -> (head: Int, args: [Int]) {
        var cur = exprID
        var rev: [Int] = []
        while case .app(let fn, let arg) = try env.expr(cur) {
            rev.append(arg)
            cur = fn
        }
        return (cur, Array(rev.reversed()))
    }

    mutating func extractProjectedField(fieldIndex: Int, fromReduced reduced: Int) throws(LeanError) -> Int? {
        let targetExpr: Int
        if case .litStr(let s) = try env.expr(reduced) {
            targetExpr = try stringLitToCtor(s)
        } else {
            targetExpr = reduced
        }
        let (head, applied) = try collectAppSpine(targetExpr)
        guard case .const(let ctorName, _) = try env.expr(head),
            case .constructor(let info) = env.declaration(ctorName)
        else { return nil }
        let target = info.numParams + fieldIndex
        guard fieldIndex >= 0, fieldIndex < info.numFields, target < applied.count else { return nil }
        return applied[target]
    }

    mutating func rebuildApp(head: Int, reversedArgs: [Int]) throws(LeanError) -> Int {
        var out = head
        for arg in reversedArgs.reversed() {
            out = try env.internExpr(.app(fn: out, arg: arg), budget: &budget)
        }
        return out
    }
}
