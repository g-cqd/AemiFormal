internal import FormalSupport

extension LeanChecker {
    struct RecursorContext {
        let rec: LeanDeclaration.RecursorInfo
        let inductive: LeanDeclaration.InductiveInfo
        let indLevels: [Int]
        let paramFVars: [Int]
        let motiveFVar: Int
        let motiveTakesMajor: Bool
        let minorFVars: [Int]
    }

    /// Validates a recursor's name, arity, exact motive/minor/major/return types, reduction rules,
    /// and Prop large-elimination soundness (F14, RT-LK1, RT-LK2).
    mutating func validateRecursor(_ info: LeanDeclaration.RecursorInfo) throws(LeanError) {
        guard case .inductive(let indInfo) = env.declaration(info.inductiveName) else {
            throw .unknownConstant(info.inductiveName)
        }
        // RT-LK1: in Lean 4's kernel, `.rec` (and nested/mutual `.rec_1`, `.rec_2`, ... for nested
        // inductives like `Lean.Syntax`) are the ONLY primitive recursors (`.recOn`/`.casesOn`/`.brecOn`
        // are derived `.definition`s built on `.rec`, NEVER trusted `.recursor` axioms).
        let isPrimaryRec = leanExactStringEquals(info.name, "\(info.inductiveName).rec")
        let isAuxiliaryNestedRec = Self.isAuxiliaryRecName(info.name, inductive: info.inductiveName)
        guard isPrimaryRec || isAuxiliaryNestedRec else {
            throw .typeMismatch(
                declaration: info.name,
                detail: "recursor `\(info.name)` does not match canonical recursor name for `\(info.inductiveName)`"
            )
        }
        guard info.numParams == indInfo.numParams, info.numMotives >= 1 else {
            throw .typeMismatch(
                declaration: info.name,
                detail: "recursor `\(info.name)` arity metadata does not match inductive `\(info.inductiveName)`"
            )
        }
        // Report #21 (`k2`, `k4`): Lean 4 `is_k_target` allows K-like reduction ONLY for Prop
        try validateKFlagEligibility(info, inductive: indInfo)
        if isPrimaryRec && info.numMotives == 1 {
            guard info.numIndices == indInfo.numIndices, info.numMinors == indInfo.constructors.count else {
                throw .typeMismatch(
                    declaration: info.name,
                    detail: "recursor `\(info.name)` arity metadata does not match inductive `\(info.inductiveName)`"
                )
            }
            guard info.exactRules.count == indInfo.constructors.count else {
                throw .typeMismatch(
                    declaration: info.name,
                    detail:
                        "recursor `\(info.name)` rule count (\(info.exactRules.count)) does not match constructors (\(indInfo.constructors.count))"
                )
            }
            let ctx = try validateRecursorType(info, inductive: indInfo)
            try validateLargeElimination(recursor: info, inductive: indInfo)
            try validateRecursorRules(ctx)
        } else {
            // Nested / mutual recursor (e.g. `Lean.Syntax.rec` / `rec_1` / `rec_2` with `numMotives >= 2`):
            // Report #15 §3 (`r6`/`r7`): ONLY permit multi-motive recursors when the inductive is
            // ACTUALLY mutual (`mutualInductives.count >= 2`) or has nested inductive constructor
            // fields (e.g. `Array Syntax` in `Lean.Syntax`) — NEVER allow a plain single inductive
            // like `True` to forge `numMotives: 2` and bypass `validateRecursorType`!
            let isMutual = env.mutualSiblings(of: indInfo.name).count >= 2
            let isGenuineNestedOrMutual = isMutual ? true : (try inductiveHasNestedConstructorField(indInfo))
            guard isGenuineNestedOrMutual,
                info.numMotives >= 2, info.numMinors >= indInfo.constructors.count, !info.exactRules.isEmpty
            else {
                throw .typeMismatch(
                    declaration: info.name,
                    detail:
                        "recursor `\(info.name)` claims multi-motive arity on non-nested/non-mutual `\(indInfo.name)`"
                )
            }
            try validateNestedRecursorShape(info)
            for rhs in info.exactRules.values {
                _ = try inferType(rhs)
            }
            try validateLargeElimination(recursor: info, inductive: indInfo)
        }
    }

    private mutating func resolveInductiveLevels(
        rec: LeanDeclaration.RecursorInfo,
        inductive: LeanDeclaration.InductiveInfo
    ) throws(LeanError) -> [Int] {
        let indCount = inductive.levelParams.count
        guard rec.levelParams.count == indCount || rec.levelParams.count == indCount + 1 else {
            throw .typeMismatch(
                declaration: rec.name,
                detail: "recursor `\(rec.name)` universe parameter count does not match `\(inductive.name)`"
            )
        }
        let recSet = Set(rec.levelParams)
        let names: [String] =
            if inductive.levelParams.allSatisfy({ recSet.contains($0) }) {
                inductive.levelParams
            } else {
                Array(rec.levelParams.suffix(indCount))
            }
        var levels: [Int] = []
        levels.reserveCapacity(names.count)
        for name in names {
            levels.append(try env.internLevel(.param(name), budget: &budget))
        }
        return levels
    }

    private mutating func validateRecursorType(
        _ rec: LeanDeclaration.RecursorInfo,
        inductive: LeanDeclaration.InductiveInfo
    ) throws(LeanError) -> RecursorContext {
        let indLevels = try resolveInductiveLevels(rec: rec, inductive: inductive)
        var cur = rec.type
        let levelSubst = buildLevelSubst(params: inductive.levelParams, levels: indLevels)
        var indCur = try env.instantiateExprLevelsExact(inductive.type, subst: levelSubst, budget: &budget)
        var paramFVars: [Int] = []
        for idx in 0 ..< rec.numParams {
            guard case .forallE(let name, let dom, let body, _) = try whnfExpr(cur),
                case .forallE(_, let indDom, let indBody, _) = try whnfExpr(indCur)
            else {
                throw .typeMismatch(declaration: rec.name, detail: "recursor `\(rec.name)` missing param #\(idx)")
            }
            guard try isDefEq(dom, indDom) else {
                throw .typeMismatch(declaration: rec.name, detail: "recursor `\(rec.name)` param #\(idx) type mismatch")
            }
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            paramFVars.append(fvar)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
            indCur = try env.instantiate(indBody, with: fvar, budget: &budget)
        }

        guard case .forallE(let mName, let mDom, let afterMotive, _) = try whnfExpr(cur) else {
            throw .typeMismatch(declaration: rec.name, detail: "recursor `\(rec.name)` missing motive binder")
        }
        let motiveTakesMajor = try validateMotiveDomain(
            mDom,
            inductive: inductive,
            indLevels: indLevels,
            paramFVars: paramFVars,
            indIndexType: indCur,
            recName: rec.name
        )
        let motiveFVar = try env.freshFVar(name: mName, type: mDom, budget: &budget)
        cur = try env.instantiate(afterMotive, with: motiveFVar, budget: &budget)

        var minorFVars: [Int] = []
        for (idx, ctorName) in inductive.constructors.enumerated() {
            guard case .constructor(let ctorInfo) = env.declaration(ctorName) else {
                throw .unknownConstant(ctorName)
            }
            guard case .forallE(let minName, let minDom, let afterMinor, _) = try whnfExpr(cur) else {
                throw .typeMismatch(declaration: rec.name, detail: "recursor `\(rec.name)` missing minor #\(idx)")
            }
            try validateMinorPremise(
                minDom,
                ctor: ctorInfo,
                inductive: inductive,
                indLevels: indLevels,
                paramFVars: paramFVars,
                motiveFVar: motiveFVar,
                motiveTakesMajor: motiveTakesMajor,
                recName: rec.name
            )
            let minorFVar = try env.freshFVar(name: minName, type: minDom, budget: &budget)
            minorFVars.append(minorFVar)
            cur = try env.instantiate(afterMinor, with: minorFVar, budget: &budget)
        }

        let ctx = RecursorContext(
            rec: rec,
            inductive: inductive,
            indLevels: indLevels,
            paramFVars: paramFVars,
            motiveFVar: motiveFVar,
            motiveTakesMajor: motiveTakesMajor,
            minorFVars: minorFVars
        )
        try validateIndicesMajorAndReturn(cur: cur, indIndexType: indCur, context: ctx)
        return ctx
    }

    private mutating func validateIndicesMajorAndReturn(
        cur startCur: Int,
        indIndexType startIdxType: Int,
        context ctx: RecursorContext
    ) throws(LeanError) {
        var cur = startCur
        var idxTypeCur = startIdxType
        var indexFVars: [Int] = []
        for idx in 0 ..< ctx.rec.numIndices {
            guard case .forallE(let iName, let iDom, let afterIdx, _) = try whnfExpr(cur),
                case .forallE(_, let expectedIdxDom, let nextIdxType, _) = try whnfExpr(idxTypeCur)
            else {
                throw .typeMismatch(
                    declaration: ctx.rec.name,
                    detail: "recursor `\(ctx.rec.name)` missing index #\(idx)"
                )
            }
            guard try isDefEq(iDom, expectedIdxDom) else {
                throw .typeMismatch(
                    declaration: ctx.rec.name,
                    detail: "recursor `\(ctx.rec.name)` index #\(idx) type mismatch"
                )
            }
            let fvar = try env.freshFVar(name: iName, type: iDom, budget: &budget)
            indexFVars.append(fvar)
            cur = try env.instantiate(afterIdx, with: fvar, budget: &budget)
            idxTypeCur = try env.instantiate(nextIdxType, with: fvar, budget: &budget)
        }
        guard case .forallE(let tName, let majorDom, let retBody, _) = try whnfExpr(cur) else {
            throw .typeMismatch(
                declaration: ctx.rec.name,
                detail: "recursor `\(ctx.rec.name)` missing major premise binder"
            )
        }
        let expectedMajor = try applyArgs(
            try env.internExpr(.const(name: ctx.inductive.name, levels: ctx.indLevels), budget: &budget),
            args: ctx.paramFVars + indexFVars
        )
        guard try isDefEq(majorDom, expectedMajor) else {
            throw .typeMismatch(
                declaration: ctx.rec.name,
                detail: "recursor `\(ctx.rec.name)` major premise does not match `\(ctx.inductive.name)`"
            )
        }
        let majorFVar = try env.freshFVar(name: tName, type: majorDom, budget: &budget)
        let retType = try env.instantiate(retBody, with: majorFVar, budget: &budget)
        let expectedRet = try applyArgs(
            ctx.motiveFVar,
            args: ctx.motiveTakesMajor ? indexFVars + [majorFVar] : indexFVars
        )
        guard try isDefEq(retType, expectedRet) else {
            throw .typeMismatch(
                declaration: ctx.rec.name,
                detail: "recursor `\(ctx.rec.name)` return type does not match motive application"
            )
        }
    }

    /// Byte-exact check that `name == "\(inductive).rec_<ASCII digits>"` (no Unicode canonical equivalence).
    static func isAuxiliaryRecName(_ name: String, inductive: String) -> Bool {
        let prefix = Array("\(inductive).rec_".utf8)
        let bytes = Array(name.utf8)
        guard bytes.count > prefix.count, bytes.starts(with: prefix) else { return false }
        return bytes[prefix.count...].allSatisfy { $0 >= 0x30 && $0 <= 0x39 }
    }
}
