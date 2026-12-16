internal import FormalSAT
internal import FormalSupport
internal import TLACore

extension SymbolicChecker {
    static func findBadPredecessor(
        spec: ResolvedSpec,
        frame: Set<Cube>,
        budget: inout Budget
    ) throws(SymbolicError) -> (cube: Cube, predState: [String: SymbolicValue], badState: [String: SymbolicValue])? {
        var builder = SymbolicTermBuilder()
        builder.declareStepVariables(variables: spec.module.variables, sorts: spec.sorts, step: 0)
        builder.declareStepVariables(variables: spec.module.variables, sorts: spec.sorts, step: 1)
        try assertFrame(spec: spec, frameIndex: 1, clauses: frame, step: 0, builder: &builder, budget: &budget)
        let nextEnc = try encodeFormulaChecked(spec.nextExpr, spec: spec, step: 0, builder: &builder, budget: &budget)
        builder.assertTerm(nextEnc.formula)
        let badInvEnc = try encodeFormulaChecked(spec.invExpr, spec: spec, step: 1, builder: &builder, budget: &budget)
        builder.assertTerm(builder.not(badInvEnc.formula))
        for ov in nextEnc.overflowChecks + badInvEnc.overflowChecks {
            builder.assertTerm(builder.not(ov))
        }

        let (result, model) = try runSolver(script: builder.buildCheckSat(), budget: &budget)
        guard result == .sat else { return nil }
        let s0 = extractState(model: model, variables: spec.module.variables, sorts: spec.sorts, step: 0)
        let s1 = extractState(model: model, variables: spec.module.variables, sorts: spec.sorts, step: 1)
        return (cubeFromState(s0, variables: spec.module.variables), s0, s1)
    }

    static func intersectsInit(
        cube: Cube,
        spec: ResolvedSpec,
        budget: inout Budget
    ) throws(SymbolicError) -> Bool {
        var builder = SymbolicTermBuilder()
        builder.declareStepVariables(variables: spec.module.variables, sorts: spec.sorts, step: 0)
        builder.assertTerm(try encodeFormula(spec.initExpr, spec: spec, step: 0, builder: &builder, budget: &budget))
        builder.assertTerm(encodeCube(cube, sorts: spec.sorts, step: 0, builder: &builder))
        let (result, _) = try runSolver(script: builder.buildCheckSat(), budget: &budget)
        return result == .sat
    }

    static func checkRelativeInductive(
        cube: Cube,
        prevLevel: Int,
        prevClauses: Set<Cube>,
        spec: ResolvedSpec,
        budget: inout Budget
    ) throws(SymbolicError) -> [String: SymbolicValue]? {
        var builder = SymbolicTermBuilder()
        builder.declareStepVariables(variables: spec.module.variables, sorts: spec.sorts, step: 0)
        builder.declareStepVariables(variables: spec.module.variables, sorts: spec.sorts, step: 1)
        try assertFrame(
            spec: spec,
            frameIndex: prevLevel,
            clauses: prevClauses,
            step: 0,
            builder: &builder,
            budget: &budget
        )
        builder.assertTerm(builder.not(encodeCube(cube, sorts: spec.sorts, step: 0, builder: &builder)))
        builder.assertTerm(try encodeFormula(spec.nextExpr, spec: spec, step: 0, builder: &builder, budget: &budget))
        builder.assertTerm(encodeCube(cube, sorts: spec.sorts, step: 1, builder: &builder))

        let (result, model) = try runSolver(script: builder.buildCheckSat(), budget: &budget)
        guard result == .sat else { return nil }
        return extractState(model: model, variables: spec.module.variables, sorts: spec.sorts, step: 0)
    }

    static func assertFrame(
        spec: ResolvedSpec,
        frameIndex: Int,
        clauses: Set<Cube>,
        step: Int,
        builder: inout SymbolicTermBuilder,
        budget: inout Budget
    ) throws(SymbolicError) {
        if frameIndex == 0 {
            builder.assertTerm(
                try encodeFormula(spec.initExpr, spec: spec, step: step, builder: &builder, budget: &budget)
            )
            return
        }
        builder.assertTerm(
            try encodeFormula(spec.invExpr, spec: spec, step: step, builder: &builder, budget: &budget)
        )
        if let typeExpr = spec.typeExpr {
            builder.assertTerm(
                try encodeFormula(typeExpr, spec: spec, step: step, builder: &builder, budget: &budget)
            )
        }
        for cube in clauses {
            builder.assertTerm(builder.not(encodeCube(cube, sorts: spec.sorts, step: step, builder: &builder)))
        }
    }

    static func cubeFromState(_ state: [String: SymbolicValue], variables: [String]) -> Cube {
        variables.compactMap { name in
            state[name].map { CubeLiteral(variable: name, value: $0) }
        }
    }

    static func encodeCube(
        _ cube: Cube,
        sorts: [String: SymbolicSort],
        step: Int,
        builder: inout SymbolicTermBuilder
    ) -> Int {
        let eqs = cube.map { lit -> Int in
            let v = builder.stateVar(lit.variable, step: step)
            switch (sorts[lit.variable] ?? .signedBV(16), lit.value) {
                case (.bool, .bool(let b)):
                    return b ? v : builder.not(v)
                case (.signedBV(let w), .int(let n)):
                    return builder.eq(v, builder.bvSigned(n, width: w))
                default:
                    return builder.boolLit(false)
            }
        }
        return builder.and(eqs)
    }
}
