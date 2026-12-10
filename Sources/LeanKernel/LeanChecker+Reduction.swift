internal import FormalSupport

extension LeanChecker {
    private enum WhnfCont {
        case proj(typeName: String, fieldIndex: Int, savedArgs: [Int])
        case recursor(info: LeanDeclaration.RecursorInfo, levels: [Int], forwardArgs: [Int], majorIdx: Int)
        case quotLift(levels: [Int], forwardArgs: [Int])
        case natSucc(savedArgs: [Int])
        case natBinLhs(name: String, rhs: Int, savedArgs: [Int])
        case natBinRhs(name: String, lhsRaw: Int, lhsVal: BigNat, savedArgs: [Int])
    }

    /// Iteratively reduces `exprID` to weak head normal form: β, ζ, δ, structure projection, `Nat`/`Quot.lift`, and ι-reduction.
    ///
    /// Strictly non-recursive (uses an explicit continuation stack for projection targets, `Nat` operands, and recursors).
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
                    if try stepConstWhnf(name: name, levels: lvls, current: &current, args: &args, conts: &conts) {
                        continue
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

    private mutating func stepConstWhnf(
        name: String,
        levels: [Int],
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
            conts.append(.natSucc(savedArgs: args))
            args = []
            current = arg
            return true
        }
        if Self.isBinaryNatOp(name), args.count >= 2 {
            let lhs = args.removeLast()
            let rhs = args.removeLast()
            conts.append(.natBinLhs(name: name, rhs: rhs, savedArgs: args))
            args = []
            current = lhs
            return true
        }
        if case .definition(_, let params, _, let value) = env.declarations[name], params.count == levels.count {
            current = try instantiateDecl(value, params: params, levels: levels)
            return true
        }
        if case .recursor(let info) = env.declarations[name] {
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
                case .natSucc(let savedArgs):
                    if let n = try asNatLiteral(headNormal) {
                        return (try env.internExpr(.litNat(n.succ()), budget: &budget), savedArgs)
                    }
                    let succConst = try env.internExpr(.const(name: "Nat.succ", levels: []), budget: &budget)
                    headNormal = try rebuildApp(head: succConst, reversedArgs: savedArgs + [headNormal])
                case .natBinLhs(let name, let rhs, let savedArgs):
                    if let lhsVal = try asNatLiteral(headNormal) {
                        conts.append(.natBinRhs(name: name, lhsRaw: headNormal, lhsVal: lhsVal, savedArgs: savedArgs))
                        return (rhs, [])
                    }
                    if let unfolded = try unfoldNatDef(name: name, lhs: headNormal, rhs: rhs, savedArgs: savedArgs) {
                        return unfolded
                    }
                    let opConst = try env.internExpr(.const(name: name, levels: []), budget: &budget)
                    headNormal = try rebuildApp(head: opConst, reversedArgs: savedArgs + [rhs, headNormal])
                case .natBinRhs(let name, let lhsRaw, let lhsVal, let savedArgs):
                    if let rhsVal = try asNatLiteral(headNormal),
                        let evaluated = try evalBinaryNatOp(name, lhs: lhsVal, rhs: rhsVal)
                    {
                        return (evaluated, savedArgs)
                    }
                    if let unfolded = try unfoldNatDef(name: name, lhs: lhsRaw, rhs: headNormal, savedArgs: savedArgs) {
                        return unfolded
                    }
                    let opConst = try env.internExpr(.const(name: name, levels: []), budget: &budget)
                    headNormal = try rebuildApp(head: opConst, reversedArgs: savedArgs + [headNormal, lhsRaw])
            }
        }
        return nil
    }

    private mutating func unfoldNatDef(
        name: String,
        lhs: Int,
        rhs: Int,
        savedArgs: [Int]
    ) throws(LeanError) -> (current: Int, args: [Int])? {
        guard case .definition(_, let params, _, let value) = env.declarations[name], params.isEmpty else {
            return nil
        }
        return (value, savedArgs + [rhs, lhs])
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
            let kReduced = try applyKRuleDirect(rec, levels: levels, forwardArgs: forwardArgs, majorExpr: reducedMajor)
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
