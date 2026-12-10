internal import FormalSupport

extension LeanChecker {
    /// Iteratively checks definitional equality (β/ζ/δ/ι/proj, universe equivalence, η, proof irrelevance)
    /// accelerated by a per-declaration `EquivManager` union-find cache.
    public mutating func isDefEq(_ lhsID: Int, _ rhsID: Int) throws(LeanError) -> Bool {
        if lhsID == rhsID || equivFind(lhsID) == equivFind(rhsID) { return true }
        var worklist: [(Int, Int)] = [(lhsID, rhsID)]
        while let (rawA, rawB) = worklist.popLast() {
            do {
                try budget.consumeSteps(operation: "LeanChecker.isDefEq")
                try budget.checkDepth(worklist.count, operation: "LeanChecker.isDefEq")
            } catch { throw .limit(error) }
            if rawA == rawB || equivFind(rawA) == equivFind(rawB) { continue }
            let a = try whnf(rawA)
            let b = try whnf(rawB)
            if a == b || equivFind(a) == equivFind(b) { continue }
            if try samePropType(a, b, worklist: &worklist) { continue }
            if try !stepDefEq(a, b, worklist: &worklist) { return false }
        }
        equivUnion(lhsID, rhsID)
        return true
    }

    /// Acyclic proof-irrelevance check: equates types of directly Prop-typed terms without calling `inferType`.
    private mutating func samePropType(_ a: Int, _ b: Int, worklist: inout [(Int, Int)]) throws(LeanError) -> Bool {
        guard let typeA = try directKnownType(a), let typeB = try directKnownType(b) else { return false }
        guard try isSyntacticProp(typeA), try isSyntacticProp(typeB) else { return false }
        worklist.append((typeA, typeB))
        return true
    }

    private mutating func directKnownType(_ id: Int) throws(LeanError) -> Int? {
        switch try env.expr(id) {
            case .fvar(_, _, let type): return type
            case .const(let name, let lvls):
                guard let decl = env.declarations[name], decl.levelParams.count == lvls.count else { return nil }
                return try instantiateDecl(decl.type, params: decl.levelParams, levels: lvls)
            default: return nil
        }
    }

    private func isSyntacticProp(_ typeID: Int) throws(LeanError) -> Bool {
        switch try env.expr(typeID) {
            case .fvar(_, _, let metaType):
                if case .sort(let lvl) = try env.expr(metaType) { return lvl == 0 }
                return false
            case .const(let name, _):
                guard let decl = env.declarations[name] else { return false }
                if case .sort(let lvl) = try env.expr(decl.type) { return lvl == 0 }
                return false
            default:
                return false
        }
    }

    private mutating func stepDefEq(_ a: Int, _ b: Int, worklist: inout [(Int, Int)]) throws(LeanError) -> Bool {
        switch (try env.expr(a), try env.expr(b)) {
            case (.bvar(let i), .bvar(let j)): return i == j
            case (.fvar(let i, _, _), .fvar(let j, _, _)): return i == j
            case (.sort(let u), .sort(let v)): return try env.isLevelEquiv(u, v, budget: &budget)
            case (.const(let n1, let l1), .const(let n2, let l2)):
                guard n1 == n2, l1.count == l2.count else { return false }
                for (u, v) in zip(l1, l2) where try !env.isLevelEquiv(u, v, budget: &budget) {
                    return false
                }
                return true
            case (.app(let f1, let a1), .app(let f2, let a2)):
                worklist.append((a1, a2))
                worklist.append((f1, f2))
                return true
            case (.proj(let t1, let i1, let s1), .proj(let t2, let i2, let s2)):
                guard t1 == t2, i1 == i2 else { return false }
                worklist.append((s1, s2))
                return true
            case (.lam(let name, let d1, let b1, _), .lam(_, let d2, let b2, _)),
                (.forallE(let name, let d1, let b1, _), .forallE(_, let d2, let b2, _)):
                let fvar = try env.freshFVar(name: name, type: d1, budget: &budget)
                worklist.append(
                    (
                        try env.instantiate(b1, with: fvar, budget: &budget),
                        try env.instantiate(b2, with: fvar, budget: &budget)
                    )
                )
                worklist.append((d1, d2))
                return true
            case (.lam(let name, let dom, let body, _), _):
                let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
                worklist.append(
                    (
                        try env.instantiate(body, with: fvar, budget: &budget),
                        try env.internExpr(.app(fn: b, arg: fvar), budget: &budget)
                    )
                )
                return true
            case (_, .lam(let name, let dom, let body, _)):
                let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
                worklist.append(
                    (
                        try env.internExpr(.app(fn: a, arg: fvar), budget: &budget),
                        try env.instantiate(body, with: fvar, budget: &budget)
                    )
                )
                return true
            case (.litNat(let n1), .litNat(let n2)): return n1 == n2
            case (.litNat(let n), _):
                worklist.append((try natLitToCtor(n), b))
                return true
            case (_, .litNat(let n)):
                worklist.append((a, try natLitToCtor(n)))
                return true
            case (.litStr(let s1), .litStr(let s2)): return s1 == s2
            default: return false
        }
    }

    mutating func inferProjType(
        typeName: String,
        fieldIndex: Int,
        structExpr: Int,
        structType: Int
    ) throws(LeanError) -> Int {
        guard case .inductive(let indInfo) = env.declarations[typeName],
            indInfo.constructors.count == 1,
            let ctorName = indInfo.constructors.first,
            case .constructor(let ctorInfo) = env.declarations[ctorName],
            fieldIndex >= 0, fieldIndex < ctorInfo.numFields
        else {
            throw .typeMismatch(declaration: "proj", detail: "invalid structure projection `\(typeName).\(fieldIndex)`")
        }

        let reducedStructType = try whnf(structType)
        let (head, typeArgs) = try collectAppSpine(reducedStructType)
        guard case .const(let headName, let headLevels) = try env.expr(head), headName == typeName else {
            throw .typeMismatch(declaration: "proj", detail: "projected term does not inhabit `\(typeName)`")
        }
        let structSort = try whnf(try inferType(reducedStructType))
        let structIsProp: Bool
        if case .sort(let lvl) = try env.expr(structSort) {
            structIsProp = try env.isLevelEquiv(lvl, 0, budget: &budget)
        } else {
            structIsProp = false
        }

        var curType = try instantiateDecl(ctorInfo.type, params: ctorInfo.levelParams, levels: headLevels)
        for paramArg in typeArgs.prefix(indInfo.numParams) {
            guard case .forallE(_, _, let body, _) = try env.expr(try whnf(curType)) else {
                throw .expectedFunction("constructor parameter type mismatch")
            }
            curType = try env.instantiate(body, with: paramArg, budget: &budget)
        }
        for idx in 0 ..< fieldIndex {
            guard case .forallE(_, let prevDom, let body, _) = try env.expr(try whnf(curType)) else {
                throw .expectedFunction("constructor field type mismatch")
            }
            if structIsProp {
                let prevSort = try whnf(try inferType(prevDom))
                guard case .sort(let prevLvl) = try env.expr(prevSort),
                    try env.isLevelEquiv(prevLvl, 0, budget: &budget)
                else {
                    throw .typeMismatch(
                        declaration: "proj",
                        detail: "cannot project through non-Prop field `\(typeName).\(idx)` of a Prop structure"
                    )
                }
            }
            let prevProj = try env.internExpr(
                .proj(typeName: typeName, index: idx, structExpr: structExpr),
                budget: &budget
            )
            curType = try env.instantiate(body, with: prevProj, budget: &budget)
        }
        guard case .forallE(_, let fieldDomain, _, _) = try env.expr(try whnf(curType)) else {
            throw .expectedFunction("projection field index out of range")
        }
        if structIsProp {
            let fieldSort = try whnf(try inferType(fieldDomain))
            guard case .sort(let fieldLvl) = try env.expr(fieldSort),
                try env.isLevelEquiv(fieldLvl, 0, budget: &budget)
            else {
                throw .typeMismatch(
                    declaration: "proj",
                    detail: "cannot project non-Prop field `\(typeName).\(fieldIndex)` from a Prop structure"
                )
            }
        }
        return fieldDomain
    }
}
