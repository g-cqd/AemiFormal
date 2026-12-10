internal import FormalSupport

extension LeanChecker {
    private enum WhnfCont {
        case proj(typeName: String, fieldIndex: Int, savedArgs: [Int])
        case recursor(info: LeanDeclaration.RecursorInfo, levels: [Int], forwardArgs: [Int], majorIdx: Int)
        case quotLift(levels: [Int], forwardArgs: [Int])
    }

    /// Iteratively reduces `exprID` to weak head normal form: β, ζ, δ, structure projection, `Nat`/`Quot.lift`, and ι-reduction.
    ///
    /// Strictly non-recursive (uses an explicit continuation stack for projection targets and recursor major premises).
    public mutating func whnf(_ exprID: Int) throws(LeanError) -> Int {
        if let cached = whnfCache[exprID] { return cached }
        let reduced = try whnfUncached(exprID)
        whnfCache[exprID] = reduced
        return reduced
    }

    private mutating func whnfUncached(_ exprID: Int) throws(LeanError) -> Int {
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
                    if name == "Quot.lift", args.count >= 6 {
                        let forward = Array(args.reversed())
                        conts.append(.quotLift(levels: lvls, forwardArgs: forward))
                        args = []
                        current = forward[5]
                        continue
                    }
                    if let natReduced = try reduceNatPrimitive(name: name, reversedArgs: args) {
                        args.removeLast(natReduced.consumed)
                        current = natReduced.expr
                        continue
                    }
                    if case .definition(_, let params, _, let value) = env.declarations[name],
                        params.count == lvls.count
                    {
                        current = try instantiateDecl(value, params: params, levels: lvls)
                        continue
                    }
                    if case .recursor(let info) = env.declarations[name] {
                        let majorIdx = info.numParams + info.numMotives + info.numMinors + info.numIndices
                        if args.count > majorIdx {
                            let forward = Array(args.reversed())
                            conts.append(.recursor(info: info, levels: lvls, forwardArgs: forward, majorIdx: majorIdx))
                            args = []
                            current = forward[majorIdx]
                            continue
                        }
                    }
                case .bvar, .fvar, .sort, .forallE, .litNat, .litStr:
                    break
            }

            var headNormal = try rebuildApp(head: current, reversedArgs: args)
            guard let next = try unwindWhnfConts(&conts, headNormal: &headNormal) else { return headNormal }
            current = next.current
            args = next.args
        }
    }

    private mutating func unwindWhnfConts(
        _ conts: inout [WhnfCont],
        headNormal: inout Int
    ) throws(LeanError) -> (current: Int, args: [Int])? {
        while let cont = conts.popLast() {
            switch cont {
                case .proj(let typeName, let fieldIndex, let savedArgs):
                    if let fieldVal = try extractProjectedField(fieldIndex: fieldIndex, fromReduced: headNormal) {
                        return (fieldVal, savedArgs)
                    }
                    let stuckProj = try env.internExpr(
                        .proj(typeName: typeName, index: fieldIndex, structExpr: headNormal),
                        budget: &budget
                    )
                    headNormal = try rebuildApp(head: stuckProj, reversedArgs: savedArgs)
                case .recursor(let info, let levels, let forwardArgs, let majorIdx):
                    if let reduced = try applyRecursorRule(
                        info,
                        levels: levels,
                        forwardArgs: forwardArgs,
                        reducedMajor: headNormal
                    ) {
                        return (reduced, Array(forwardArgs[(majorIdx + 1)...].reversed()))
                    }
                    var rebuiltArgs = forwardArgs
                    rebuiltArgs[majorIdx] = headNormal
                    let headConst = try env.internExpr(.const(name: info.name, levels: levels), budget: &budget)
                    headNormal = try rebuildApp(head: headConst, reversedArgs: Array(rebuiltArgs.reversed()))
                case .quotLift(let levels, let forwardArgs):
                    if let reduced = try reduceQuotLift(forwardArgs: forwardArgs, reducedMajor: headNormal) {
                        return (reduced, Array(forwardArgs[6...].reversed()))
                    }
                    var rebuiltArgs = forwardArgs
                    rebuiltArgs[5] = headNormal
                    let headConst = try env.internExpr(.const(name: "Quot.lift", levels: levels), budget: &budget)
                    headNormal = try rebuildApp(head: headConst, reversedArgs: Array(rebuiltArgs.reversed()))
            }
        }
        return nil
    }

    mutating func instantiateDecl(_ exprID: Int, params: [String], levels: [Int]) throws(LeanError) -> Int {
        var subst: [String: Int] = [:]
        for (p, l) in zip(params, levels) { subst[p] = l }
        return try env.instantiateExprLevels(exprID, subst: subst, budget: &budget)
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

    private func extractProjectedField(fieldIndex: Int, fromReduced reduced: Int) throws(LeanError) -> Int? {
        let (head, applied) = try collectAppSpine(reduced)
        guard case .const(let ctorName, _) = try env.expr(head),
            case .constructor(let info) = env.declarations[ctorName]
        else { return nil }
        let target = info.numParams + fieldIndex
        guard fieldIndex >= 0, fieldIndex < info.numFields, target < applied.count else { return nil }
        return applied[target]
    }

    private mutating func applyRecursorRule(
        _ rec: LeanDeclaration.RecursorInfo,
        levels: [Int],
        forwardArgs: [Int],
        reducedMajor: Int
    ) throws(LeanError) -> Int? {
        if rec.isK,
            let kReduced = try applyKRule(rec, levels: levels, forwardArgs: forwardArgs, majorExpr: reducedMajor)
        {
            return kReduced
        }
        let majorExpanded: Int
        if case .litNat(let n) = try env.expr(reducedMajor) {
            majorExpanded = try natLitToCtor(n)
        } else {
            majorExpanded = reducedMajor
        }
        let (ctorHead, ctorArgs) = try collectAppSpine(majorExpanded)
        guard case .const(let ctorName, _) = try env.expr(ctorHead),
            case .constructor(let ctorInfo) = env.declarations[ctorName],
            let ruleRHS = rec.rules[ctorName],
            ctorArgs.count == ctorInfo.numParams + ctorInfo.numFields
        else { return nil }
        var result = try instantiateDecl(ruleRHS, params: rec.levelParams, levels: levels)
        let prefixCount = rec.numParams + rec.numMotives + rec.numMinors
        for arg in forwardArgs[0 ..< prefixCount] {
            result = try env.internExpr(.app(fn: result, arg: arg), budget: &budget)
        }
        for field in ctorArgs[ctorInfo.numParams...] {
            result = try env.internExpr(.app(fn: result, arg: field), budget: &budget)
        }
        return result
    }

    private mutating func rebuildApp(head: Int, reversedArgs: [Int]) throws(LeanError) -> Int {
        var out = head
        for arg in reversedArgs.reversed() {
            out = try env.internExpr(.app(fn: out, arg: arg), budget: &budget)
        }
        return out
    }
}
