internal import FormalSupport

extension LeanChecker {
    mutating func validateNestedRecursorRules(_ ctx: NestedRecContext) throws(LeanError) {
        guard ctx.rec.exactRules.count == ctx.majorInd.constructors.count else {
            throw .typeMismatch(
                declaration: ctx.rec.name,
                detail: "nested recursor `\(ctx.rec.name)` rule count does not match major inductive constructors"
            )
        }
        for ctorName in ctx.majorInd.constructors {
            guard let ruleRHS = LeanEnvironment.exactRule(in: ctx.rec, for: ctorName),
                case .constructor(let ctorInfo) = env.declaration(ctorName)
            else {
                throw .typeMismatch(
                    declaration: ctx.rec.name,
                    detail: "nested recursor `\(ctx.rec.name)` missing rule for constructor `\(ctorName)`"
                )
            }
            try validateSingleNestedRule(ctx: ctx, ctorInfo: ctorInfo, ruleRHS: ruleRHS)
        }
    }

    private mutating func validateSingleNestedRule(
        ctx: NestedRecContext,
        ctorInfo: LeanDeclaration.ConstructorInfo,
        ruleRHS: Int
    ) throws(LeanError) {
        let ctorName = ctorInfo.name
        _ = try inferType(ruleRHS)
        var rCur = ruleRHS
        for fv in ctx.prefixFVars {
            guard case .lam(_, _, let body, _) = try whnfExpr(rCur) else {
                throw .typeMismatch(
                    declaration: ctx.rec.name,
                    detail: "nested recursor rule `\(ctorName)` missing prefix lam"
                )
            }
            rCur = try env.instantiate(body, with: fv, budget: &budget)
        }
        var cCur = try instantiateDecl(ctorInfo.type, params: ctorInfo.levelParams, levels: ctx.majorLevels)
        for p in ctx.majorParams {
            guard case .forallE(_, _, let cb, _) = try whnfExpr(cCur) else {
                throw .typeMismatch(declaration: ctx.rec.name, detail: "constructor `\(ctorName)` param mismatch")
            }
            cCur = try env.instantiate(cb, with: p, budget: &budget)
        }
        var fieldFVars: [Int] = []
        for _ in 0 ..< ctorInfo.numFields {
            guard case .lam(let fn, let fd, let body, _) = try whnfExpr(rCur),
                case .forallE(_, let expectedDom, let cb, _) = try whnfExpr(cCur),
                try isDefEq(fd, expectedDom)
            else {
                throw .typeMismatch(
                    declaration: ctx.rec.name,
                    detail: "nested recursor rule `\(ctorName)` field lambda mismatch"
                )
            }
            let fv = try env.freshFVar(name: fn, type: fd, budget: &budget)
            fieldFVars.append(fv)
            rCur = try env.instantiate(body, with: fv, budget: &budget)
            cCur = try env.instantiate(cb, with: fv, budget: &budget)
        }
        try validateNestedRuleBody(ctx: ctx, ctorName: ctorName, rCur: rCur, cCur: cCur, fieldFVars: fieldFVars)
    }

    private mutating func validateNestedRuleBody(
        ctx: NestedRecContext,
        ctorName: String,
        rCur: Int,
        cCur: Int,
        fieldFVars: [Int]
    ) throws(LeanError) {
        let reducedBody = try whnf(rCur)
        let (bodyHead, bodyArgs) = try collectAppSpine(reducedBody)
        guard let minorCtorName = ctx.minorCtor[bodyHead], leanExactStringEquals(minorCtorName, ctorName),
            bodyArgs.count >= fieldFVars.count
        else {
            throw .typeMismatch(
                declaration: ctx.rec.name,
                detail: "nested recursor rule `\(ctorName)` not headed by matching minor premise"
            )
        }
        for (actualField, expectedField) in zip(bodyArgs.prefix(fieldFVars.count), fieldFVars) {
            guard try isDefEq(actualField, expectedField) else {
                throw .typeMismatch(
                    declaration: ctx.rec.name,
                    detail: "nested recursor rule `\(ctorName)` field argument mismatch"
                )
            }
        }
        let fieldSet = Set(fieldFVars)
        for ihArg in bodyArgs.dropFirst(fieldFVars.count) {
            try validateNestedRuleIHArg(ihArg, fieldSet: fieldSet, recName: ctx.rec.name, ctorName: ctorName)
        }
        let reducedCtorRet = try whnf(cCur)
        let (_, ctorRetArgs) = try collectAppSpine(reducedCtorRet)
        let ctorIndices = Array(ctorRetArgs.dropFirst(ctx.majorInd.numParams))
        let ctorConst = try env.internExpr(.const(name: ctorName, levels: ctx.majorLevels), budget: &budget)
        let ctorApp = try applyArgs(ctorConst, args: ctx.majorParams + fieldFVars)
        let expectedRuleRet = try applyArgs(ctx.retMotive, args: ctorIndices + [ctorApp])
        let inferredBodyType = try inferType(rCur)
        guard try isDefEq(inferredBodyType, expectedRuleRet) else {
            throw .typeMismatch(
                declaration: ctx.rec.name,
                detail: "nested recursor rule `\(ctorName)` body type does not match expected motive return"
            )
        }
    }

    private mutating func validateNestedRuleIHArg(
        _ ihArg: Int,
        fieldSet: Set<Int>,
        recName: String,
        ctorName: String
    ) throws(LeanError) {
        var cur = ihArg
        var lamFVars: [Int] = []
        while case .lam(let n, let d, let b, _) = try whnfExpr(cur) {
            let fv = try env.freshFVar(name: n, type: d, budget: &budget)
            lamFVars.append(fv)
            cur = try env.instantiate(b, with: fv, budget: &budget)
        }
        // Syntactic shape first: Lean emits `Rec params motives minors idx field` literally. `whnf` must not be
        // applied to the IH call, because structure-eta on a one-constructor major (`B1.mk a.1`) would unfold it
        // into a minor application and hide the recursor head (mutual blocks like `A1`/`B1`).
        var (head, args) = try collectAppSpine(cur)
        if case .const(let direct, _) = try env.expr(head), case .recursor = env.declaration(direct) {
        } else {
            (head, args) = try collectAppSpine(try whnf(cur))
        }
        guard case .const(let recFnName, _) = try env.expr(head),
            case .recursor = env.declaration(recFnName),
            let majorArg = args.last
        else {
            throw .typeMismatch(
                declaration: recName,
                detail: "nested recursor rule `\(ctorName)` IH argument is not a structural recursor call"
            )
        }
        let (majHead, majArgs) = try collectAppSpine(majorArg)
        guard fieldSet.contains(majHead), majArgs == lamFVars else {
            throw .typeMismatch(
                declaration: recName,
                detail: "nested recursor rule `\(ctorName)` recursive call major is not a strict constructor field"
            )
        }
    }
}
