internal import FormalSupport

extension LeanChecker {
    mutating func peelNestedMinorBinders(
        _ cur: inout Int,
        count: Int,
        motiveMap: [Int: NestedMotiveInfo],
        recName: String
    ) throws(LeanError) -> (fvars: [Int], minorCtor: [Int: String]) {
        var fvars: [Int] = []
        var minorCtor: [Int: String] = [:]
        for idx in 0 ..< count {
            guard case .forallE(let n, let d, let b, _) = try whnfExpr(cur) else {
                throw .typeMismatch(declaration: recName, detail: "nested recursor `\(recName)` missing minor #\(idx)")
            }
            let ctorName = try validateNestedMinorType(d, idx: idx, motiveMap: motiveMap, recName: recName)
            let fv = try env.freshFVar(name: n, type: d, budget: &budget)
            fvars.append(fv)
            minorCtor[fv] = ctorName
            cur = try env.instantiate(b, with: fv, budget: &budget)
        }
        return (fvars, minorCtor)
    }

    private mutating func validateNestedMinorType(
        _ minorType: Int,
        idx: Int,
        motiveMap: [Int: NestedMotiveInfo],
        recName: String
    ) throws(LeanError) -> String {
        var minCur = minorType
        var binderFVars: [(fvar: Int, dom: Int)] = []
        while case .forallE(let fn, let fd, let fb, _) = try whnfExpr(minCur) {
            let fv = try env.freshFVar(name: fn, type: fd, budget: &budget)
            binderFVars.append((fv, fd))
            minCur = try env.instantiate(fb, with: fv, budget: &budget)
        }
        let reducedMin = try whnf(minCur)
        let (minRetHead, minRetArgs) = try collectAppSpine(reducedMin)
        guard let motiveInfo = motiveMap[minRetHead],
            minRetArgs.count == motiveInfo.numIndices + 1,
            let ctorAppExpr = minRetArgs.last
        else {
            throw .typeMismatch(
                declaration: recName,
                detail: "nested recursor `\(recName)` minor #\(idx) return type does not match a motive application"
            )
        }
        let reducedCtorApp = try whnf(ctorAppExpr)
        let (ctorHead, ctorArgs) = try collectAppSpine(reducedCtorApp)
        guard case .const(let ctorName, _) = try env.expr(ctorHead),
            case .constructor(let ctorInfo) = env.declarations[ctorName],
            ctorInfo.inductiveName == motiveInfo.targetInd,
            ctorArgs.count == ctorInfo.numParams + ctorInfo.numFields
        else {
            throw .typeMismatch(
                declaration: recName,
                detail: "nested recursor `\(recName)` minor #\(idx) motive argument is not a valid target constructor"
            )
        }
        let fieldArgs = Array(ctorArgs.dropFirst(ctorInfo.numParams))
        let expectedFields = try instantiateConstructorFields(
            ctorInfo,
            levels: motiveInfo.targetLevels,
            params: motiveInfo.targetParams,
            fieldArgs: fieldArgs,
            recName: recName
        )
        let fieldArgSet = Set(fieldArgs)
        var fieldCursor = 0
        for binder in binderFVars {
            if fieldArgSet.contains(binder.fvar) {
                guard fieldCursor < expectedFields.count,
                    try isDefEq(binder.dom, expectedFields[fieldCursor])
                else {
                    throw .typeMismatch(
                        declaration: recName,
                        detail: "nested recursor `\(recName)` minor #\(idx) field domain mismatch"
                    )
                }
                fieldCursor += 1
            } else {
                var ihCur = binder.dom
                while case .forallE(let iname, let idom, let ibody, _) = try whnfExpr(ihCur) {
                    let ifv = try env.freshFVar(name: iname, type: idom, budget: &budget)
                    ihCur = try env.instantiate(ibody, with: ifv, budget: &budget)
                }
                let reducedIH = try whnf(ihCur)
                let (ihHead, _) = try collectAppSpine(reducedIH)
                guard motiveMap[ihHead] != nil else {
                    throw .typeMismatch(
                        declaration: recName,
                        detail: "nested recursor `\(recName)` minor #\(idx) has non-field, non-motive IH binder"
                    )
                }
            }
        }
        guard fieldCursor == ctorInfo.numFields else {
            throw .typeMismatch(
                declaration: recName,
                detail: "nested recursor `\(recName)` minor #\(idx) constructor fields do not match binders"
            )
        }
        return ctorName
    }

    private mutating func instantiateConstructorFields(
        _ ctorInfo: LeanDeclaration.ConstructorInfo,
        levels: [Int],
        params: [Int],
        fieldArgs: [Int],
        recName: String
    ) throws(LeanError) -> [Int] {
        var cCur = try instantiateDecl(ctorInfo.type, params: ctorInfo.levelParams, levels: levels)
        for p in params {
            guard case .forallE(_, _, let b, _) = try whnfExpr(cCur) else {
                throw .typeMismatch(declaration: recName, detail: "constructor `\(ctorInfo.name)` param mismatch")
            }
            cCur = try env.instantiate(b, with: p, budget: &budget)
        }
        var fieldDoms: [Int] = []
        fieldDoms.reserveCapacity(ctorInfo.numFields)
        for idx in 0 ..< ctorInfo.numFields {
            guard case .forallE(_, let dom, let b, _) = try whnfExpr(cCur) else {
                throw .typeMismatch(declaration: recName, detail: "constructor `\(ctorInfo.name)` field mismatch")
            }
            fieldDoms.append(dom)
            cCur = try env.instantiate(b, with: fieldArgs[idx], budget: &budget)
        }
        return fieldDoms
    }

    mutating func validateNestedRecursorRules(_ ctx: NestedRecContext) throws(LeanError) {
        guard ctx.rec.rules.count == ctx.majorInd.constructors.count else {
            throw .typeMismatch(
                declaration: ctx.rec.name,
                detail: "nested recursor `\(ctx.rec.name)` rule count does not match major inductive constructors"
            )
        }
        for ctorName in ctx.majorInd.constructors {
            guard let ruleRHS = ctx.rec.rules[ctorName],
                case .constructor(let ctorInfo) = env.declarations[ctorName]
            else {
                throw .typeMismatch(
                    declaration: ctx.rec.name,
                    detail: "nested recursor `\(ctx.rec.name)` missing rule for constructor `\(ctorName)`"
                )
            }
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
            let reducedBody = try whnf(rCur)
            let (bodyHead, _) = try collectAppSpine(reducedBody)
            guard ctx.minorCtor[bodyHead] == ctorName else {
                throw .typeMismatch(
                    declaration: ctx.rec.name,
                    detail: "nested recursor rule `\(ctorName)` not headed by matching minor premise"
                )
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
    }
}
