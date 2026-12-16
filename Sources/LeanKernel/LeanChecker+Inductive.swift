internal import FormalSupport

extension LeanChecker {
    /// Validates an inductive declaration's constructors (membership, parameter count & uniformity,
    /// universe predicativity, return head & levels, and mutual-block strict positivity —
    /// L1, RT-LK4, RT2-LK1, RT2-LK2, Report #12 `p1`, `i2`).
    mutating func validateInductive(_ info: LeanDeclaration.InductiveInfo) throws(LeanError) {
        guard info.numParams >= 0, info.numIndices >= 0 else {
            throw .typeMismatch(declaration: info.name, detail: "negative param/index count on `\(info.name)`")
        }
        guard Set(info.constructors.map(LeanExactName.init)).count == info.constructors.count else {
            throw .typeMismatch(declaration: info.name, detail: "duplicate constructor name in `\(info.name)`")
        }
        let indResultLevel = try extractInductiveResultLevel(info)
        let mutualTargets = env.mutualInductives[info.name] ?? [info.name]
        for (cidx, ctorName) in info.constructors.enumerated() {
            guard case .constructor(let ctorInfo) = env.declaration(ctorName) else {
                throw .unknownConstant(ctorName)
            }
            guard leanExactStringEquals(ctorInfo.inductiveName, info.name),
                ctorInfo.numParams == info.numParams,
                ctorInfo.ctorIndex == cidx,
                ctorInfo.levelParams.count == info.levelParams.count
            else {
                throw .typeMismatch(
                    declaration: info.name,
                    detail: "constructor `\(ctorName)` metadata does not match inductive `\(info.name)`"
                )
            }
            try validateConstructorType(
                ctorInfo,
                inductive: info,
                indResultLevel: indResultLevel,
                mutualTargets: mutualTargets
            )
        }
    }

    private mutating func extractInductiveResultLevel(
        _ info: LeanDeclaration.InductiveInfo
    ) throws(LeanError) -> Int {
        var cur = info.type
        let expectedBinders = info.numParams + info.numIndices
        for idx in 0 ..< expectedBinders {
            guard case .forallE(let name, let dom, let body, _) = try whnfExpr(cur) else {
                throw .typeMismatch(
                    declaration: info.name,
                    detail: "inductive `\(info.name)` missing param/index binder #\(idx) (expected \(expectedBinders))"
                )
            }
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        guard case .sort(let lvl) = try whnfExpr(cur) else {
            throw .typeMismatch(
                declaration: info.name,
                detail: "inductive `\(info.name)` does not target a Sort after \(expectedBinders) binder(s)"
            )
        }
        return lvl
    }

    private mutating func validateConstructorType(
        _ ctor: LeanDeclaration.ConstructorInfo,
        inductive info: LeanDeclaration.InductiveInfo,
        indResultLevel: Int,
        mutualTargets: Set<String>
    ) throws(LeanError) {
        let ctorLevels = try ctor.levelParams.map { name throws(LeanError) in
            try env.internLevel(.param(name), budget: &budget)
        }
        let levelSubst = buildLevelSubst(params: info.levelParams, levels: ctorLevels)
        let expectedIndLevel = try env.instantiateLevelExact(indResultLevel, subst: levelSubst, budget: &budget)
        let indIsProp = try env.isLevelEquiv(expectedIndLevel, 0, budget: &budget)

        var cur = ctor.type
        var indCur = try env.instantiateExprLevelsExact(info.type, subst: levelSubst, budget: &budget)
        var paramFVars: [Int] = []
        paramFVars.reserveCapacity(ctor.numParams)
        for idx in 0 ..< ctor.numParams {
            guard case .forallE(let name, let domain, let body, _) = try whnfExpr(cur),
                case .forallE(_, let indDom, let indBody, _) = try whnfExpr(indCur)
            else {
                throw .typeMismatch(
                    declaration: ctor.name,
                    detail: "constructor `\(ctor.name)` has fewer parameter binders than `numParams`"
                )
            }
            guard try isDefEq(domain, indDom) else {
                throw .typeMismatch(
                    declaration: ctor.name,
                    detail: "constructor `\(ctor.name)` parameter #\(idx) domain mismatch"
                )
            }
            let fvar = try env.freshFVar(name: name, type: domain, budget: &budget)
            paramFVars.append(fvar)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
            indCur = try env.instantiate(indBody, with: fvar, budget: &budget)
        }

        var fieldsSeen = 0
        while true {
            let reduced = try whnf(cur)
            guard case .forallE(let name, let domain, let body, _) = try env.expr(reduced) else {
                cur = reduced
                break
            }
            if !indIsProp {
                let domType = try whnf(try inferType(domain))
                guard case .sort(let fieldLevel) = try env.expr(domType),
                    try env.isLevelLeq(fieldLevel, expectedIndLevel, budget: &budget)
                else {
                    throw .typeMismatch(
                        declaration: ctor.name,
                        detail: "constructor `\(ctor.name)` field #\(fieldsSeen) violates universe predicativity"
                    )
                }
            }
            try checkStrictPositivity(domain, target: .constNames(mutualTargets), ctorName: ctor.name)
            let fvar = try env.freshFVar(name: name, type: domain, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
            fieldsSeen += 1
        }
        guard fieldsSeen == ctor.numFields else {
            throw .typeMismatch(declaration: ctor.name, detail: "constructor `\(ctor.name)` field count mismatch")
        }
        try validateConstructorReturn(
            cur,
            ctor: ctor,
            inductive: info,
            ctorLevels: ctorLevels,
            paramFVars: paramFVars
        )
    }

    private mutating func validateConstructorReturn(
        _ retExpr: Int,
        ctor: LeanDeclaration.ConstructorInfo,
        inductive info: LeanDeclaration.InductiveInfo,
        ctorLevels: [Int],
        paramFVars: [Int]
    ) throws(LeanError) {
        let (retHead, retArgs) = try collectAppSpine(retExpr)
        guard case .const(let retName, let retLevels) = try env.expr(retHead),
            leanExactStringEquals(retName, info.name),
            retArgs.count == info.numParams + info.numIndices,
            retLevels.count == ctorLevels.count
        else {
            throw .typeMismatch(
                declaration: ctor.name,
                detail: "constructor `\(ctor.name)` does not return `\(info.name)` with expected arity/levels"
            )
        }
        for (lActual, lExpected) in zip(retLevels, ctorLevels) {
            guard try env.isLevelEquiv(lActual, lExpected, budget: &budget) else {
                throw .typeMismatch(
                    declaration: ctor.name,
                    detail: "constructor `\(ctor.name)` return universe level mismatch"
                )
            }
        }
        for idx in 0 ..< info.numParams {
            guard try isDefEq(retArgs[idx], paramFVars[idx]) else {
                throw .typeMismatch(
                    declaration: ctor.name,
                    detail: "constructor `\(ctor.name)` non-uniform parameter #\(idx) in return type"
                )
            }
        }
    }
}
