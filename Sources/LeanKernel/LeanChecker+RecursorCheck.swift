internal import FormalSupport

extension LeanChecker {
    /// Validates a recursor's binder shape, reduction rules, constructor coverage, and Prop large-elimination soundness.
    mutating func validateRecursor(_ info: LeanDeclaration.RecursorInfo) throws(LeanError) {
        guard case .inductive(let indInfo) = env.declarations[info.inductiveName] else {
            throw .unknownConstant(info.inductiveName)
        }
        guard
            info.name == "\(info.inductiveName).rec" || info.name == "\(info.inductiveName).recOn"
                || info.name == "\(info.inductiveName).casesOn" || info.name == "\(info.inductiveName).brecOn"
        else {
            throw .typeMismatch(
                declaration: info.name,
                detail: "recursor `\(info.name)` does not match canonical recursor name for `\(info.inductiveName)`"
            )
        }
        let isPrimaryRec = info.name == "\(info.inductiveName).rec"
        if isPrimaryRec {
            guard info.numParams == indInfo.numParams, info.numIndices == indInfo.numIndices,
                info.numMotives >= 1, info.numMinors == indInfo.constructors.count
            else {
                throw .typeMismatch(
                    declaration: info.name,
                    detail: "recursor `\(info.name)` arity metadata does not match inductive `\(info.inductiveName)`"
                )
            }
            guard info.rules.count == indInfo.constructors.count else {
                throw .typeMismatch(
                    declaration: info.name,
                    detail:
                        "recursor `\(info.name)` rule count (\(info.rules.count)) does not match constructors (\(indInfo.constructors.count))"
                )
            }
            try validateRecursorShape(info, inductive: indInfo)
            try validateLargeElimination(recursor: info, inductive: indInfo)
        }
        for (ctorName, ruleRHS) in info.rules {
            guard case .constructor(let ctorInfo) = env.declarations[ctorName] else {
                throw .unknownConstant(ctorName)
            }
            guard ctorInfo.inductiveName == info.inductiveName else {
                throw .typeMismatch(
                    declaration: info.name,
                    detail: "recursor rule constructor `\(ctorName)` does not belong to `\(info.inductiveName)`"
                )
            }
            _ = try inferType(ruleRHS)
        }
    }

    private mutating func validateRecursorShape(
        _ rec: LeanDeclaration.RecursorInfo,
        inductive: LeanDeclaration.InductiveInfo
    ) throws(LeanError) {
        let majorIdx = rec.numParams + rec.numMotives + rec.numMinors + rec.numIndices
        var cur = rec.type
        var motiveFVars: Set<Int> = []
        for idx in 0 ..< majorIdx {
            guard case .forallE(let name, let dom, let body, _) = try whnfExpr(cur) else {
                throw .typeMismatch(
                    declaration: rec.name,
                    detail: "recursor `\(rec.name)` missing binder #\(idx) before major premise"
                )
            }
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            if idx >= rec.numParams && idx < rec.numParams + rec.numMotives {
                motiveFVars.insert(fvar)
            }
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        guard case .forallE(_, let majorDom, let retBody, _) = try whnfExpr(cur) else {
            throw .typeMismatch(declaration: rec.name, detail: "recursor `\(rec.name)` missing major premise binder")
        }
        let reducedMajorDom = try whnf(majorDom)
        let (majorHead, _) = try collectAppSpine(reducedMajorDom)
        guard case .const(let headName, _) = try env.expr(majorHead), headName == inductive.name else {
            throw .typeMismatch(
                declaration: rec.name,
                detail: "recursor `\(rec.name)` major premise does not inhabit `\(inductive.name)`"
            )
        }
        let majorFVar = try env.freshFVar(name: "t", type: majorDom, budget: &budget)
        let retType = try whnf(try env.instantiate(retBody, with: majorFVar, budget: &budget))
        let (retHead, _) = try collectAppSpine(retType)
        guard motiveFVars.contains(retHead) else {
            throw .typeMismatch(
                declaration: rec.name,
                detail: "recursor `\(rec.name)` return type must be headed by its motive"
            )
        }
    }

    private mutating func validateLargeElimination(
        recursor: LeanDeclaration.RecursorInfo,
        inductive: LeanDeclaration.InductiveInfo
    ) throws(LeanError) {
        guard try isInductiveInProp(inductive) else { return }
        guard try recursorEliminatesOutOfProp(recursor, inductive: inductive) else { return }
        if inductive.constructors.isEmpty { return }
        guard inductive.constructors.count == 1,
            let ctorName = inductive.constructors.first,
            case .constructor(let ctorInfo) = env.declarations[ctorName]
        else {
            throw .typeMismatch(
                declaration: recursor.name,
                detail: "unsound large elimination from multi-constructor Prop inductive `\(inductive.name)`"
            )
        }
        guard try constructorIsSubsingleton(ctorInfo) else {
            throw .typeMismatch(
                declaration: recursor.name,
                detail: "unsound large elimination from Prop inductive `\(inductive.name)` with non-Prop field"
            )
        }
    }

    private mutating func isInductiveInProp(_ ind: LeanDeclaration.InductiveInfo) throws(LeanError) -> Bool {
        var cur = ind.type
        while case .forallE(let name, let dom, let body, _) = try whnfExpr(cur) {
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        guard case .sort(let lvl) = try whnfExpr(cur) else { return false }
        return try env.isLevelEquiv(lvl, 0, budget: &budget)
    }

    private mutating func recursorEliminatesOutOfProp(
        _ rec: LeanDeclaration.RecursorInfo,
        inductive: LeanDeclaration.InductiveInfo
    ) throws(LeanError) -> Bool {
        if rec.levelParams.count > inductive.levelParams.count { return true }
        var cur = rec.type
        for _ in 0 ..< rec.numParams {
            guard case .forallE(let name, let dom, let body, _) = try whnfExpr(cur) else { return false }
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        guard case .forallE(_, var motiveType, _, _) = try whnfExpr(cur) else { return false }
        while case .forallE(let name, let dom, let body, _) = try whnfExpr(motiveType) {
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            motiveType = try env.instantiate(body, with: fvar, budget: &budget)
        }
        guard case .sort(let motiveLvl) = try whnfExpr(motiveType) else { return false }
        return !(try env.isLevelEquiv(motiveLvl, 0, budget: &budget))
    }

    private mutating func constructorIsSubsingleton(_ ctor: LeanDeclaration.ConstructorInfo) throws(LeanError) -> Bool {
        var cur = ctor.type
        for _ in 0 ..< ctor.numParams {
            guard case .forallE(let name, let dom, let body, _) = try whnfExpr(cur) else { return false }
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        var nonPropFieldFVars: [Int] = []
        for _ in 0 ..< ctor.numFields {
            guard case .forallE(let name, let dom, let body, _) = try whnfExpr(cur) else { return false }
            let domSort = try whnf(try inferType(dom))
            let isPropField: Bool
            if case .sort(let lvl) = try env.expr(domSort) {
                isPropField = try env.isLevelEquiv(lvl, 0, budget: &budget)
            } else {
                isPropField = false
            }
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            if !isPropField { nonPropFieldFVars.append(fvar) }
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        if nonPropFieldFVars.isEmpty { return true }
        let reducedRet = try whnf(cur)
        let (_, retArgs) = try collectAppSpine(reducedRet)
        let indexArgs = Set(retArgs.dropFirst(ctor.numParams))
        return nonPropFieldFVars.allSatisfy { indexArgs.contains($0) }
    }
}
