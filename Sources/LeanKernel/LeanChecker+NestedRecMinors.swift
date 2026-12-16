internal import FormalSupport

extension LeanChecker {
    mutating func peelNestedMinorBinders(
        _ cur: inout Int,
        count: Int,
        motiveMap: [Int: NestedMotiveInfo],
        motives: [NestedMotiveInfo],
        recName: String
    ) throws(LeanError) -> (fvars: [Int], minorCtor: [Int: String]) {
        var fvars: [Int] = []
        var minorCtor: [Int: String] = [:]
        var motiveByTarget: [LeanExactName: [NestedMotiveInfo]] = [:]
        for m in motives { motiveByTarget[LeanExactName(m.targetInd), default: []].append(m) }
        for idx in 0 ..< count {
            guard case .forallE(let n, let d, let b, _) = try whnfExpr(cur) else {
                throw .typeMismatch(declaration: recName, detail: "nested recursor `\(recName)` missing minor #\(idx)")
            }
            let ctorName = try validateNestedMinorType(
                d,
                idx: idx,
                motiveMap: motiveMap,
                motiveByTarget: motiveByTarget,
                recName: recName
            )
            let fv = try env.freshFVar(name: n, type: d, budget: &budget)
            fvars.append(fv)
            minorCtor[fv] = ctorName
            cur = try env.instantiate(b, with: fv, budget: &budget)
        }
        return (fvars, minorCtor)
    }

    private mutating func resolveMinorConstructorTarget(
        _ minorType: Int,
        idx: Int,
        motiveMap: [Int: NestedMotiveInfo],
        recName: String
    ) throws(LeanError) -> (motiveInfo: NestedMotiveInfo, ctorInfo: LeanDeclaration.ConstructorInfo) {
        var probeCur = minorType
        while case .forallE(let fn, let fd, let fb, _) = try whnfExpr(probeCur) {
            let fv = try env.freshFVar(name: fn, type: fd, budget: &budget)
            probeCur = try env.instantiate(fb, with: fv, budget: &budget)
        }
        let reducedProbe = try whnf(probeCur)
        let (minRetHead, minRetArgs) = try collectAppSpine(reducedProbe)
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
            case .constructor(let ctorInfo) = env.declaration(ctorName),
            leanExactStringEquals(ctorInfo.inductiveName, motiveInfo.targetInd),
            ctorArgs.count == ctorInfo.numParams + ctorInfo.numFields
        else {
            throw .typeMismatch(
                declaration: recName,
                detail: "nested recursor `\(recName)` minor #\(idx) motive argument is not a valid target constructor"
            )
        }
        return (motiveInfo, ctorInfo)
    }

    /// Derives the exact expected fields + exact recursive induction hypotheses (strictly one IH
    /// per recursive field, matching `motive indices... (field binders...)` via `isDefEq`) and
    /// compares the minor premise against them (closes Report #19 §2 `r12` & `r13` permanently!).
    private mutating func validateNestedMinorType(
        _ minorType: Int,
        idx: Int,
        motiveMap: [Int: NestedMotiveInfo],
        motiveByTarget: [LeanExactName: [NestedMotiveInfo]],
        recName: String
    ) throws(LeanError) -> String {
        let (motiveInfo, ctorInfo) = try resolveMinorConstructorTarget(
            minorType,
            idx: idx,
            motiveMap: motiveMap,
            recName: recName
        )
        var ctorCur = try instantiateDecl(
            ctorInfo.type,
            params: ctorInfo.levelParams,
            levels: motiveInfo.targetLevels
        )
        for p in motiveInfo.targetParams {
            guard case .forallE(_, _, let b, _) = try whnfExpr(ctorCur) else {
                throw .typeMismatch(declaration: recName, detail: "constructor `\(ctorInfo.name)` param mismatch")
            }
            ctorCur = try env.instantiate(b, with: p, budget: &budget)
        }

        var minorCur = minorType
        var fieldFVars: [Int] = []
        var expectedIHTypes: [Int] = []
        for fIdx in 0 ..< ctorInfo.numFields {
            guard case .forallE(let fName, let ctorFieldDom, let ctorBody, _) = try whnfExpr(ctorCur),
                case .forallE(_, let minorFieldDom, let minorBody, _) = try whnfExpr(minorCur),
                try isDefEq(minorFieldDom, ctorFieldDom)
            else {
                throw .typeMismatch(
                    declaration: recName,
                    detail: "nested recursor `\(recName)` minor #\(idx) field #\(fIdx) mismatch"
                )
            }
            let fv = try env.freshFVar(name: fName, type: ctorFieldDom, budget: &budget)
            fieldFVars.append(fv)
            if let ihType = try buildNestedExpectedIHType(
                fieldFVar: fv,
                fieldDom: ctorFieldDom,
                motiveByTarget: motiveByTarget
            ) {
                expectedIHTypes.append(ihType)
            }
            ctorCur = try env.instantiate(ctorBody, with: fv, budget: &budget)
            minorCur = try env.instantiate(minorBody, with: fv, budget: &budget)
        }

        for (ihIdx, expectedIH) in expectedIHTypes.enumerated() {
            guard case .forallE(let ihName, let ihDom, let minorBody, _) = try whnfExpr(minorCur),
                try isDefEq(ihDom, expectedIH)
            else {
                throw .typeMismatch(
                    declaration: recName,
                    detail: "nested recursor `\(recName)` minor #\(idx) IH #\(ihIdx) mismatch"
                )
            }
            let ihFV = try env.freshFVar(name: ihName, type: ihDom, budget: &budget)
            minorCur = try env.instantiate(minorBody, with: ihFV, budget: &budget)
        }

        let reducedCtorRet = try whnf(ctorCur)
        let (_, ctorRetArgs) = try collectAppSpine(reducedCtorRet)
        let retIndices = Array(ctorRetArgs.dropFirst(ctorInfo.numParams))
        let ctorConst = try env.internExpr(
            .const(name: ctorInfo.name, levels: motiveInfo.targetLevels),
            budget: &budget
        )
        let ctorTerm = try applyArgs(ctorConst, args: motiveInfo.targetParams + fieldFVars)
        let expectedMinorRet = try applyArgs(motiveInfo.fvar, args: retIndices + [ctorTerm])
        guard try isDefEq(minorCur, expectedMinorRet) else {
            throw .typeMismatch(
                declaration: recName,
                detail: "nested recursor `\(recName)` minor #\(idx) return type or binder count mismatch"
            )
        }
        return ctorInfo.name
    }

    private mutating func buildNestedExpectedIHType(
        fieldFVar: Int,
        fieldDom: Int,
        motiveByTarget: [LeanExactName: [NestedMotiveInfo]]
    ) throws(LeanError) -> Int? {
        var cur = fieldDom
        var binders: [RecFieldBinder] = []
        while case .forallE(let name, let dom, let body, let info) = try whnfExpr(cur) {
            let fv = try env.freshFVar(name: name, type: dom, budget: &budget)
            binders.append(RecFieldBinder(name: name, dom: dom, fvar: fv, info: info))
            cur = try env.instantiate(body, with: fv, budget: &budget)
        }
        let reduced = try whnf(cur)
        let (head, args) = try collectAppSpine(reduced)
        guard case .const(let headName, _) = try env.expr(head),
            let candidates = motiveByTarget[LeanExactName(headName)],
            case .inductive(let headInd) = env.declaration(headName),
            args.count == headInd.numParams + headInd.numIndices
        else { return nil }
        let fieldParams = Array(args.prefix(headInd.numParams))
        guard let matchedMotive = try matchMotiveParams(candidates, fieldParams: fieldParams) else {
            return nil
        }
        let idxArgs = Array(args.dropFirst(headInd.numParams))
        let appliedField = try applyArgs(fieldFVar, args: binders.map { $0.fvar })
        let ihBody = try applyArgs(matchedMotive.fvar, args: idxArgs + [appliedField])
        return try wrapRecBinders(ihBody, binders: binders, asLambda: false)
    }

    private mutating func matchMotiveParams(
        _ candidates: [NestedMotiveInfo],
        fieldParams: [Int]
    ) throws(LeanError) -> NestedMotiveInfo? {
        for cand in candidates where cand.targetParams.count == fieldParams.count {
            var ok = true
            for (a, b) in zip(cand.targetParams, fieldParams) where try !isDefEq(a, b) {
                ok = false
                break
            }
            if ok { return cand }
        }
        return nil
    }
}
