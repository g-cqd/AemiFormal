internal import FormalSupport

extension LeanChecker {
    mutating func unwindWhnfConts(
        _ conts: inout [WhnfCont],
        unfoldDefs: Bool,
        headNormal: inout Int
    ) throws(LeanError) -> (current: Int, args: [Int])? {
        while let cont = conts.popLast() {
            switch cont {
                case .proj(let typeName, let fieldIndex, let savedArgs):
                    if let fieldVal = try extractProjectedField(fieldIndex: fieldIndex, fromReduced: headNormal) {
                        return (fieldVal, savedArgs)
                    }
                    if let unfolded = try unfoldDefinitionStep(headNormal) {
                        conts.append(cont)
                        return (unfolded, [])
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
                    if let unfolded = try unfoldDefinitionStep(headNormal) {
                        conts.append(cont)
                        return (unfolded, [])
                    }
                    var rebuiltArgs = forwardArgs
                    rebuiltArgs[majorIdx] = headNormal
                    let headConst = try env.internExpr(.const(name: info.name, levels: levels), budget: &budget)
                    headNormal = try rebuildApp(head: headConst, reversedArgs: Array(rebuiltArgs.reversed()))
                case .quotLift(let levels, let forwardArgs):
                    if let reduced = try reduceQuotLift(forwardArgs: forwardArgs, reducedMajor: headNormal) {
                        return (reduced, Array(forwardArgs[6...].reversed()))
                    }
                    if let unfolded = try unfoldDefinitionStep(headNormal) {
                        conts.append(cont)
                        return (unfolded, [])
                    }
                    var rebuiltArgs = forwardArgs
                    rebuiltArgs[5] = headNormal
                    let headConst = try env.internExpr(.const(name: "Quot.lift", levels: levels), budget: &budget)
                    headNormal = try rebuildApp(head: headConst, reversedArgs: Array(rebuiltArgs.reversed()))
                case .natSucc, .natBinLhs, .natBinRhs:
                    if let next = try unwindNatCont(
                        cont,
                        conts: &conts,
                        unfoldDefs: unfoldDefs,
                        headNormal: &headNormal
                    ) {
                        return next
                    }
            }
        }
        return nil
    }

    private mutating func unwindNatCont(
        _ cont: WhnfCont,
        conts: inout [WhnfCont],
        unfoldDefs: Bool,
        headNormal: inout Int
    ) throws(LeanError) -> (current: Int, args: [Int])? {
        switch cont {
            case .natSucc(let savedArgs):
                if let n = try asNatLiteral(headNormal) {
                    return (try env.internExpr(.litNat(n.succ()), budget: &budget), savedArgs)
                }
                if let unfolded = try unfoldDefinitionStep(headNormal) {
                    conts.append(cont)
                    return (unfolded, [])
                }
                let succConst = try env.internExpr(.const(name: "Nat.succ", levels: []), budget: &budget)
                headNormal = try rebuildApp(head: succConst, reversedArgs: savedArgs + [headNormal])
            case .natBinLhs(let name, let rhs, let savedArgs):
                if let lhsVal = try asNatLiteral(headNormal) {
                    conts.append(.natBinRhs(name: name, lhsRaw: headNormal, lhsVal: lhsVal, savedArgs: savedArgs))
                    return (rhs, [])
                }
                if let unfolded = try unfoldDefinitionStep(headNormal) {
                    conts.append(cont)
                    return (unfolded, [])
                }
                if unfoldDefs,
                    let unfolded = try unfoldNatDef(name: name, lhs: headNormal, rhs: rhs, savedArgs: savedArgs)
                {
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
                if let unfolded = try unfoldDefinitionStep(headNormal) {
                    conts.append(cont)
                    return (unfolded, [])
                }
                if unfoldDefs,
                    let unfolded = try unfoldNatDef(name: name, lhs: lhsRaw, rhs: headNormal, savedArgs: savedArgs)
                {
                    return unfolded
                }
                let opConst = try env.internExpr(.const(name: name, levels: []), budget: &budget)
                headNormal = try rebuildApp(head: opConst, reversedArgs: savedArgs + [headNormal, lhsRaw])
            default:
                break
        }
        return nil
    }
}
