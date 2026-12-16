internal import FormalSupport

extension LeanChecker {
    /// Validates one minor premise of a recursor against its constructor's exact fields,
    /// recursive inductive hypotheses, and expected motive return type (RT-LK2).
    // swiftlint:disable:next function_parameter_count
    mutating func validateMinorPremise(
        _ minorType: Int,
        ctor: LeanDeclaration.ConstructorInfo,
        inductive: LeanDeclaration.InductiveInfo,
        indLevels: [Int],
        paramFVars: [Int],
        motiveFVar: Int,
        motiveTakesMajor: Bool,
        recName: String
    ) throws(LeanError) {
        let levelSubst = buildLevelSubst(params: ctor.levelParams, levels: indLevels)
        var ctorCur = try env.instantiateExprLevelsExact(ctor.type, subst: levelSubst, budget: &budget)
        for fvar in paramFVars {
            guard case .forallE(_, _, let body, _) = try whnfExpr(ctorCur) else {
                throw .typeMismatch(declaration: recName, detail: "constructor `\(ctor.name)` param mismatch")
            }
            ctorCur = try env.instantiate(body, with: fvar, budget: &budget)
        }

        var minorCur = minorType
        var fieldFVars: [Int] = []
        var expectedIHTypes: [Int] = []
        for fIdx in 0 ..< ctor.numFields {
            guard case .forallE(let fName, let ctorFieldDom, let ctorBody, _) = try whnfExpr(ctorCur),
                case .forallE(_, let minorFieldDom, let minorBody, _) = try whnfExpr(minorCur)
            else {
                throw .typeMismatch(
                    declaration: recName,
                    detail: "recursor `\(recName)` minor for `\(ctor.name)` missing field #\(fIdx)"
                )
            }
            guard try isDefEq(minorFieldDom, ctorFieldDom) else {
                throw .typeMismatch(
                    declaration: recName,
                    detail: "recursor `\(recName)` minor for `\(ctor.name)` field #\(fIdx) type mismatch"
                )
            }
            let fvar = try env.freshFVar(name: fName, type: ctorFieldDom, budget: &budget)
            fieldFVars.append(fvar)
            if let ihType = try buildExpectedIHType(
                fieldFVar: fvar,
                fieldDom: ctorFieldDom,
                inductive: inductive,
                motiveFVar: motiveFVar,
                motiveTakesMajor: motiveTakesMajor
            ) {
                expectedIHTypes.append(ihType)
            }
            ctorCur = try env.instantiate(ctorBody, with: fvar, budget: &budget)
            minorCur = try env.instantiate(minorBody, with: fvar, budget: &budget)
        }

        for (ihIdx, expectedIH) in expectedIHTypes.enumerated() {
            guard case .forallE(let ihName, let ihDom, let minorBody, _) = try whnfExpr(minorCur) else {
                throw .typeMismatch(
                    declaration: recName,
                    detail: "recursor `\(recName)` minor for `\(ctor.name)` missing IH #\(ihIdx)"
                )
            }
            guard try isDefEq(ihDom, expectedIH) else {
                throw .typeMismatch(
                    declaration: recName,
                    detail: "recursor `\(recName)` minor for `\(ctor.name)` IH #\(ihIdx) type mismatch"
                )
            }
            let ihFVar = try env.freshFVar(name: ihName, type: ihDom, budget: &budget)
            minorCur = try env.instantiate(minorBody, with: ihFVar, budget: &budget)
        }

        let reducedCtor = try whnf(ctorCur)
        let (_, ctorRetArgs) = try collectAppSpine(reducedCtor)
        guard ctorRetArgs.count == inductive.numParams + inductive.numIndices else {
            throw .typeMismatch(declaration: recName, detail: "constructor `\(ctor.name)` return arity mismatch")
        }
        let retIndices = Array(ctorRetArgs.dropFirst(inductive.numParams))
        let ctorTerm = try applyArgs(
            try env.internExpr(.const(name: ctor.name, levels: indLevels), budget: &budget),
            args: paramFVars + fieldFVars
        )
        let expectedMinorRet = try applyArgs(
            motiveFVar,
            args: motiveTakesMajor ? retIndices + [ctorTerm] : retIndices
        )
        guard try isDefEq(minorCur, expectedMinorRet) else {
            throw .typeMismatch(
                declaration: recName,
                detail: "recursor `\(recName)` minor premise for `\(ctor.name)` return type mismatch"
            )
        }
    }

    private mutating func buildExpectedIHType(
        fieldFVar: Int,
        fieldDom: Int,
        inductive: LeanDeclaration.InductiveInfo,
        motiveFVar: Int,
        motiveTakesMajor: Bool
    ) throws(LeanError) -> Int? {
        guard let recField = try extractRecursiveField(fieldFVar: fieldFVar, fieldDom: fieldDom, inductive: inductive)
        else { return nil }
        let ihBody = try applyArgs(
            motiveFVar,
            args: motiveTakesMajor ? recField.idxArgs + [recField.appliedField] : recField.idxArgs
        )
        return try wrapRecBinders(ihBody, binders: recField.binders, asLambda: false)
    }

    /// Verifies each recursor reduction rule's RHS matches the corresponding minor premise applied
    /// to the constructor's fields and recursive calls (RT-LK2).
    mutating func validateRecursorRules(_ ctx: RecursorContext) throws(LeanError) {
        let recLevels = try ctx.rec.levelParams.map { name throws(LeanError) in
            try env.internLevel(.param(name), budget: &budget)
        }
        let recBase = try applyArgs(
            try env.internExpr(.const(name: ctx.rec.name, levels: recLevels), budget: &budget),
            args: ctx.paramFVars + [ctx.motiveFVar] + ctx.minorFVars
        )

        for (ctorIdx, ctorName) in ctx.inductive.constructors.enumerated() {
            guard let ruleRHS = LeanEnvironment.exactRule(in: ctx.rec, for: ctorName),
                case .constructor(let ctorInfo) = env.declaration(ctorName)
            else {
                throw .typeMismatch(declaration: ctx.rec.name, detail: "missing recursor rule for `\(ctorName)`")
            }
            _ = try inferType(ruleRHS)

            var cur = ruleRHS
            let prefixFVars = ctx.paramFVars + [ctx.motiveFVar] + ctx.minorFVars
            for fvar in prefixFVars {
                guard case .lam(_, _, let body, _) = try whnfExpr(cur) else {
                    throw .typeMismatch(
                        declaration: ctx.rec.name,
                        detail: "recursor rule for `\(ctorName)` has too few prefix lambdas"
                    )
                }
                cur = try env.instantiate(body, with: fvar, budget: &budget)
            }

            let ctorSubst = buildLevelSubst(params: ctorInfo.levelParams, levels: ctx.indLevels)
            var ctorCur = try env.instantiateExprLevelsExact(ctorInfo.type, subst: ctorSubst, budget: &budget)
            for fvar in ctx.paramFVars {
                guard case .forallE(_, _, let body, _) = try whnfExpr(ctorCur) else {
                    throw .typeMismatch(declaration: ctx.rec.name, detail: "constructor `\(ctorName)` param error")
                }
                ctorCur = try env.instantiate(body, with: fvar, budget: &budget)
            }

            var fieldFVars: [Int] = []
            var recCallArgs: [Int] = []
            for _ in 0 ..< ctorInfo.numFields {
                guard case .lam(let fName, let fDom, let lamBody, _) = try whnfExpr(cur),
                    case .forallE(_, let cDom, let cBody, _) = try whnfExpr(ctorCur)
                else {
                    throw .typeMismatch(
                        declaration: ctx.rec.name,
                        detail: "recursor rule for `\(ctorName)` field lambda count mismatch"
                    )
                }
                guard try isDefEq(fDom, cDom) else {
                    throw .typeMismatch(
                        declaration: ctx.rec.name,
                        detail: "recursor rule for `\(ctorName)` field domain mismatch"
                    )
                }
                let fvar = try env.freshFVar(name: fName, type: cDom, budget: &budget)
                fieldFVars.append(fvar)
                if let recCall = try buildExpectedRecCall(
                    fieldFVar: fvar,
                    fieldDom: cDom,
                    inductive: ctx.inductive,
                    recBase: recBase
                ) {
                    recCallArgs.append(recCall)
                }
                cur = try env.instantiate(lamBody, with: fvar, budget: &budget)
                ctorCur = try env.instantiate(cBody, with: fvar, budget: &budget)
            }

            let expectedBody = try applyArgs(ctx.minorFVars[ctorIdx], args: fieldFVars + recCallArgs)
            guard try isDefEq(cur, expectedBody) else {
                throw .typeMismatch(
                    declaration: ctx.rec.name,
                    detail: "recursor rule RHS for `\(ctorName)` does not match canonical iota reduction"
                )
            }
        }
    }

    private mutating func buildExpectedRecCall(
        fieldFVar: Int,
        fieldDom: Int,
        inductive: LeanDeclaration.InductiveInfo,
        recBase: Int
    ) throws(LeanError) -> Int? {
        guard let rec = try extractRecursiveField(fieldFVar: fieldFVar, fieldDom: fieldDom, inductive: inductive)
        else { return nil }
        return try wrapRecBinders(
            try applyArgs(recBase, args: rec.idxArgs + [rec.appliedField]),
            binders: rec.binders,
            asLambda: true
        )
    }
}
