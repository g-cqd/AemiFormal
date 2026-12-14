internal import FormalSAT
internal import FormalSupport
internal import TLACore

extension SymbolicChecker {
    /// Returns `true` if any signed `bitWidth` arithmetic operation inside `Next` or `Inv` can
    /// overflow from a state satisfying the `k`-step inductive hypothesis (F15).
    static func checkStepOverflow(
        spec: ResolvedSpec,
        k: Int,
        frameClauses: Set<Cube> = [],
        budget: inout Budget
    ) throws(SymbolicError) -> Bool {
        var builder = SymbolicTermBuilder()
        for step in 0 ... k {
            builder.declareStepVariables(variables: spec.module.variables, sorts: spec.sorts, step: step)
        }
        var overflowTerms: [Int] = []
        for step in 0 ..< k {
            let invEnc = try encodeFormulaChecked(
                spec.invExpr,
                spec: spec,
                step: step,
                builder: &builder,
                budget: &budget
            )
            builder.assertTerm(invEnc.formula)
            overflowTerms.append(contentsOf: invEnc.overflowChecks)
            if let typeExpr = spec.typeExpr {
                builder.assertTerm(
                    try encodeFormula(typeExpr, spec: spec, step: step, builder: &builder, budget: &budget)
                )
            }
            if step == 0 {
                for cube in frameClauses {
                    builder.assertTerm(builder.not(encodeCube(cube, sorts: spec.sorts, step: 0, builder: &builder)))
                }
            }
            let nextEnc = try encodeFormulaChecked(
                spec.nextExpr,
                spec: spec,
                step: step,
                builder: &builder,
                budget: &budget
            )
            builder.assertTerm(nextEnc.formula)
            overflowTerms.append(contentsOf: nextEnc.overflowChecks)
        }
        let invEnd = try encodeFormulaChecked(spec.invExpr, spec: spec, step: k, builder: &builder, budget: &budget)
        overflowTerms.append(contentsOf: invEnd.overflowChecks)
        guard !overflowTerms.isEmpty else { return false }
        builder.assertTerm(builder.or(overflowTerms))
        let (result, _) = try runSolver(script: builder.buildCheckSat(), budget: &budget)
        return result == .sat
    }

    static func encodeFormulaChecked(
        _ exprID: Int,
        spec: ResolvedSpec,
        step: Int,
        builder: inout SymbolicTermBuilder,
        budget: inout Budget
    ) throws(SymbolicError) -> SymbolicEncoder.EncodeResult {
        let req = SymbolicEncoder.Request(
            exprID: exprID,
            module: spec.module,
            sorts: spec.sorts,
            config: spec.config,
            currentStep: step,
            nextStep: step + 1
        )
        return try SymbolicEncoder.encodeChecked(req, builder: &builder, budget: &budget)
    }
}
