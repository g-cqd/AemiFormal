internal import FormalSupport

extension LeanChecker {
    /// Non-recursive K-recursor reduction (`k: true`, e.g. `Eq.rec`) using syntactic spine type lookup
    /// (zero `whnf` calls — strictly acyclic per ADR-0003) so compound equality proofs such as `Eq.symm ...`
    /// reduce when their endpoints match.
    mutating func applyKRuleDirect(
        _ rec: LeanDeclaration.RecursorInfo,
        levels: [Int],
        forwardArgs: [Int],
        majorExpr: Int
    ) throws(LeanError) -> Int? {
        guard rec.isK, rec.exactRules.count == 1, let ruleRHS = rec.exactRules.values.first else { return nil }
        guard let majorType = try syntacticSpineType(majorExpr) else { return nil }
        let (typeHead, typeArgs) = try collectAppSpine(majorType)
        guard case .const(let headName, _) = try env.expr(typeHead),
            leanExactStringEquals(headName, rec.inductiveName),
            rec.numParams == 2, rec.numIndices == 1, typeArgs.count == 3
        else { return nil }
        guard typeArgs[1] == typeArgs[2] || equivFind(typeArgs[1]) == equivFind(typeArgs[2]) else { return nil }

        var result = try instantiateDecl(ruleRHS, params: rec.levelParams, levels: levels)
        let prefixCount = rec.numParams + rec.numMotives + rec.numMinors
        for arg in forwardArgs[0 ..< prefixCount] {
            result = try env.internExpr(.app(fn: result, arg: arg), budget: &budget)
        }
        return result
    }

    private mutating func syntacticSpineType(_ id: Int) throws(LeanError) -> Int? {
        let (head, args) = try collectAppSpine(id)
        var curType: Int
        switch try env.expr(head) {
            case .fvar(_, _, let type):
                curType = type
            case .const(let name, let lvls):
                guard let decl = env.declaration(name), decl.levelParams.count == lvls.count else { return nil }
                curType = try instantiateDecl(decl.type, params: decl.levelParams, levels: lvls)
            default:
                return nil
        }
        for arg in args {
            guard case .forallE(_, _, let body, _) = try env.expr(curType) else { return nil }
            curType = try env.instantiate(body, with: arg, budget: &budget)
        }
        return curType
    }

    mutating func applyRecursorRule(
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
        if case .const(let ctorName, _) = try env.expr(ctorHead),
            case .constructor(let ctorInfo) = env.declaration(ctorName),
            let ruleRHS = LeanEnvironment.exactRule(in: rec, for: ctorName),
            ctorArgs.count == ctorInfo.numParams + ctorInfo.numFields
        {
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
        return try applyStructEtaRecursor(rec, levels: levels, forwardArgs: forwardArgs, reducedMajor: majorExpanded)
    }

    private mutating func applyStructEtaRecursor(
        _ rec: LeanDeclaration.RecursorInfo,
        levels: [Int],
        forwardArgs: [Int],
        reducedMajor: Int
    ) throws(LeanError) -> Int? {
        guard case .inductive(let indInfo) = env.declaration(rec.inductiveName),
            indInfo.constructors.count == 1,
            indInfo.numIndices == 0,
            let ctorName = indInfo.constructors.first,
            case .constructor(let ctorInfo) = env.declaration(ctorName),
            let ruleRHS = LeanEnvironment.exactRule(in: rec, for: ctorName)
        else { return nil }

        var typeCur = indInfo.type
        while case .forallE(_, _, let body, _) = try env.expr(typeCur) { typeCur = body }
        if case .sort(let lvl) = try env.expr(typeCur), try env.isLevelEquiv(lvl, 0, budget: &budget) {
            return nil
        }
        if try exprMentionsConst(ctorInfo.type, name: indInfo.name, excludingReturnHead: true) {
            return nil
        }

        var result = try instantiateDecl(ruleRHS, params: rec.levelParams, levels: levels)
        let prefixCount = rec.numParams + rec.numMotives + rec.numMinors
        for arg in forwardArgs[0 ..< prefixCount] {
            result = try env.internExpr(.app(fn: result, arg: arg), budget: &budget)
        }
        for i in 0 ..< ctorInfo.numFields {
            let fieldProj = try env.internExpr(
                .proj(typeName: indInfo.name, index: i, structExpr: reducedMajor),
                budget: &budget
            )
            result = try env.internExpr(.app(fn: result, arg: fieldProj), budget: &budget)
        }
        return result
    }

    private func exprMentionsConst(_ exprID: Int, name: String, excludingReturnHead: Bool) throws(LeanError) -> Bool {
        var cur = exprID
        var stack: [Int] = []
        if excludingReturnHead {
            while case .forallE(_, let dom, let body, _) = try env.expr(cur) {
                stack.append(dom)
                cur = body
            }
        } else {
            stack.append(exprID)
        }
        var visited: Set<Int> = []
        while let id = stack.popLast() {
            if !visited.insert(id).inserted { continue }
            switch try env.expr(id) {
                case .const(let n, _): if leanExactStringEquals(n, name) { return true }
                case .app(let f, let a):
                    stack.append(f)
                    stack.append(a)
                case .lam(_, let d, let b, _), .forallE(_, let d, let b, _):
                    stack.append(d)
                    stack.append(b)
                case .letE(_, let t, let v, let b):
                    stack.append(t)
                    stack.append(v)
                    stack.append(b)
                case .proj(_, _, let s): stack.append(s)
                case .bvar, .fvar, .sort, .litNat, .litStr: break
            }
        }
        return false
    }
}
