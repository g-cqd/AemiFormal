internal import FormalSAT
internal import FormalSupport
internal import TLACore

extension SymbolicChecker {
    static func checkBase(
        spec: ResolvedSpec,
        depth: Int,
        budget: inout Budget
    ) throws(SymbolicError) -> BaseCheckResult {
        var builder = SymbolicTermBuilder()
        for step in 0 ... depth {
            builder.declareStepVariables(variables: spec.module.variables, sorts: spec.sorts, step: step)
        }
        var overflows: [Int] = []
        let initEnc = try encodeFormulaChecked(spec.initExpr, spec: spec, step: 0, builder: &builder, budget: &budget)
        builder.assertTerm(initEnc.formula)
        overflows.append(contentsOf: initEnc.overflowChecks)
        for step in 0 ..< depth {
            let nextEnc = try encodeFormulaChecked(
                spec.nextExpr,
                spec: spec,
                step: step,
                builder: &builder,
                budget: &budget
            )
            builder.assertTerm(nextEnc.formula)
            overflows.append(contentsOf: nextEnc.overflowChecks)
        }
        let invEnc = try encodeFormulaChecked(spec.invExpr, spec: spec, step: depth, builder: &builder, budget: &budget)
        overflows.append(contentsOf: invEnc.overflowChecks)
        builder.assertTerm(builder.not(invEnc.formula))
        for ov in overflows {
            builder.assertTerm(builder.not(ov))
        }

        let (result, model) = try runSolver(script: builder.buildCheckSat(), budget: &budget)
        if result == .sat {
            return .counterexample(
                extractTrace(model: model, variables: spec.module.variables, sorts: spec.sorts, steps: depth + 1)
            )
        }
        if !overflows.isEmpty, try checkBaseOverflowReachable(spec: spec, depth: depth, budget: &budget) {
            return .overflowInconclusive
        }
        return .safe
    }

    private static func checkBaseOverflowReachable(
        spec: ResolvedSpec,
        depth: Int,
        budget: inout Budget
    ) throws(SymbolicError) -> Bool {
        var builder = SymbolicTermBuilder()
        for step in 0 ... depth {
            builder.declareStepVariables(variables: spec.module.variables, sorts: spec.sorts, step: step)
        }
        var overflows: [Int] = []
        let initEnc = try encodeFormulaChecked(spec.initExpr, spec: spec, step: 0, builder: &builder, budget: &budget)
        builder.assertTerm(initEnc.formula)
        overflows.append(contentsOf: initEnc.overflowChecks)
        for step in 0 ..< depth {
            let nextEnc = try encodeFormulaChecked(
                spec.nextExpr,
                spec: spec,
                step: step,
                builder: &builder,
                budget: &budget
            )
            builder.assertTerm(nextEnc.formula)
            overflows.append(contentsOf: nextEnc.overflowChecks)
        }
        let invEnc = try encodeFormulaChecked(spec.invExpr, spec: spec, step: depth, builder: &builder, budget: &budget)
        overflows.append(contentsOf: invEnc.overflowChecks)
        guard !overflows.isEmpty else { return false }
        builder.assertTerm(builder.or(overflows))
        let (ovRes, _) = try runSolver(script: builder.buildCheckSat(), budget: &budget)
        return ovRes == .sat
    }

    /// Returns `true` if a concrete counterexample trace triggers signed `bitWidth` arithmetic overflow
    /// in `Init`, any `Next` transition, or `Inv` (Report #18 §3).
    static func traceHasArithmeticOverflow(
        trace: [[String: SymbolicValue]],
        spec: ResolvedSpec,
        budget: inout Budget
    ) throws(SymbolicError) -> Bool {
        guard !trace.isEmpty else { return false }
        var builder = SymbolicTermBuilder()
        for step in 0 ..< trace.count {
            builder.declareStepVariables(variables: spec.module.variables, sorts: spec.sorts, step: step)
            let cube = cubeFromState(trace[step], variables: spec.module.variables)
            builder.assertTerm(encodeCube(cube, sorts: spec.sorts, step: step, builder: &builder))
        }
        var overflows: [Int] = []
        let initEnc = try encodeFormulaChecked(spec.initExpr, spec: spec, step: 0, builder: &builder, budget: &budget)
        overflows.append(contentsOf: initEnc.overflowChecks)
        for step in 0 ..< (trace.count - 1) {
            let nextEnc = try encodeFormulaChecked(
                spec.nextExpr,
                spec: spec,
                step: step,
                builder: &builder,
                budget: &budget
            )
            overflows.append(contentsOf: nextEnc.overflowChecks)
        }
        let invEnc = try encodeFormulaChecked(
            spec.invExpr,
            spec: spec,
            step: trace.count - 1,
            builder: &builder,
            budget: &budget
        )
        overflows.append(contentsOf: invEnc.overflowChecks)
        guard !overflows.isEmpty else { return false }
        builder.assertTerm(builder.or(overflows))
        let (res, _) = try runSolver(script: builder.buildCheckSat(), budget: &budget)
        return res == .sat
    }
}
