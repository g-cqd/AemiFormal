internal import FormalSupport

extension LeanChecker {
    /// Resolves the projected field's type and (when the structure lives in `Prop`) returns the field
    /// types that `inferType` must verify inhabit `Prop` — strictly non-recursive (ADR-0003).
    mutating func resolveProjField(
        typeName: String,
        fieldIndex: Int,
        structExpr: Int,
        structType: Int
    ) throws(LeanError) -> (fieldDomain: Int, requiredPropFields: [Int]) {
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

        let structIsProp = try inductiveCodomainIsProp(indInfo, levels: headLevels)
        var curType = try instantiateDecl(ctorInfo.type, params: ctorInfo.levelParams, levels: headLevels)
        for paramArg in typeArgs.prefix(indInfo.numParams) {
            guard case .forallE(_, _, let body, _) = try env.expr(try whnf(curType)) else {
                throw .expectedFunction("constructor parameter type mismatch")
            }
            curType = try env.instantiate(body, with: paramArg, budget: &budget)
        }
        var propChecks: [Int] = []
        for idx in 0 ..< fieldIndex {
            guard case .forallE(_, let prevDom, let body, _) = try env.expr(try whnf(curType)) else {
                throw .expectedFunction("constructor field type mismatch")
            }
            if structIsProp { propChecks.append(prevDom) }
            let prevProj = try env.internExpr(
                .proj(typeName: typeName, index: idx, structExpr: structExpr),
                budget: &budget
            )
            curType = try env.instantiate(body, with: prevProj, budget: &budget)
        }
        guard case .forallE(_, let fieldDomain, _, _) = try env.expr(try whnf(curType)) else {
            throw .expectedFunction("projection field index out of range")
        }
        if structIsProp { propChecks.append(fieldDomain) }
        return (fieldDomain, propChecks)
    }

    private mutating func inductiveCodomainIsProp(
        _ indInfo: LeanDeclaration.InductiveInfo,
        levels: [Int]
    ) throws(LeanError) -> Bool {
        var cur = try instantiateDecl(indInfo.type, params: indInfo.levelParams, levels: levels)
        while case .forallE(let name, let dom, let body, _) = try env.expr(try whnf(cur)) {
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        guard case .sort(let lvl) = try env.expr(try whnf(cur)) else { return false }
        return try env.isLevelEquiv(lvl, 0, budget: &budget)
    }
}
