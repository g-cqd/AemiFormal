internal import FormalSAT
internal import FormalSupport
internal import TLACore

extension SymbolicChecker {
    /// Returns `true` if any signed `bitWidth` arithmetic operation can overflow OR if any
    /// integer variable can reach the signed outer boundary `|v| >= 2^(w-2)` under `Init` or
    /// the `k`-step inductive hypothesis — checked at both `bitWidth` and `min(64, bitWidth + 4)`
    /// so unbounded `Int` specs cannot be falsely proved via finite bit-width bounds (F15, RT-SYM2).
    static func checkStepOverflow(
        spec: ResolvedSpec,
        k: Int,
        frameClauses: Set<Cube> = [],
        budget: inout Budget
    ) throws(SymbolicError) -> Bool {
        let baseWidth = spec.config.bitWidth
        let widths = baseWidth >= 64 ? [baseWidth] : [baseWidth, min(64, baseWidth + 4)]
        for width in widths {
            let wSpec = widenSpec(spec, to: width)
            if try SymbolicEncoder.hasTruncatedIntegerPredicate(
                exprIDs: [wSpec.initExpr, wSpec.nextExpr] + (wSpec.typeExpr.map { [$0] } ?? []),
                module: wSpec.module,
                sorts: wSpec.sorts,
                config: wSpec.config,
                budget: &budget
            ) {
                return true
            }
            if try checkInitOverflowOrUnbounded(spec: wSpec, budget: &budget) { return true }
            if try checkInductiveOverflowOrUnbounded(
                spec: wSpec,
                k: k,
                frameClauses: width == baseWidth ? frameClauses : [],
                budget: &budget
            ) {
                return true
            }
        }
        return false
    }

    private static func widenSpec(_ spec: ResolvedSpec, to width: Int) -> ResolvedSpec {
        if width == spec.config.bitWidth { return spec }
        var wSorts: [String: SymbolicSort] = [:]
        for (k, v) in spec.sorts {
            wSorts[k] = v == .bool ? .bool : .signedBV(width)
        }
        let wConfig = SymbolicConfig(
            initName: spec.config.initName,
            nextName: spec.config.nextName,
            invariantName: spec.config.invariantName,
            typeInvariantName: spec.config.typeInvariantName,
            bitWidth: width,
            maxDepth: spec.config.maxDepth,
            simplePath: spec.config.simplePath,
            constants: spec.config.constants,
            variableSorts: wSorts
        )
        return ResolvedSpec(
            module: spec.module,
            config: wConfig,
            sorts: wSorts,
            initExpr: spec.initExpr,
            nextExpr: spec.nextExpr,
            invExpr: spec.invExpr,
            typeExpr: spec.typeExpr
        )
    }

    private static func checkInitOverflowOrUnbounded(
        spec: ResolvedSpec,
        budget: inout Budget
    ) throws(SymbolicError) -> Bool {
        // RT2-SYM1: verify Init (with TypeOK if present) is non-vacuously SAT at this width;
        // if Init is UNSAT inside the finite signed bit-vector domain, we cannot claim PROVED over Z!
        var satBuilder = SymbolicTermBuilder()
        satBuilder.declareStepVariables(variables: spec.module.variables, sorts: spec.sorts, step: 0)
        satBuilder.assertTerm(
            try encodeFormula(spec.initExpr, spec: spec, step: 0, builder: &satBuilder, budget: &budget)
        )
        if let typeExpr = spec.typeExpr {
            satBuilder.assertTerm(
                try encodeFormula(typeExpr, spec: spec, step: 0, builder: &satBuilder, budget: &budget)
            )
        }
        let (initSat, _) = try runSolver(script: satBuilder.buildCheckSat(), budget: &budget)
        if initSat != .sat { return true }

        var builder = SymbolicTermBuilder()
        builder.declareStepVariables(variables: spec.module.variables, sorts: spec.sorts, step: 0)
        var badTerms: [Int] = []
        let initEnc = try encodeFormulaChecked(spec.initExpr, spec: spec, step: 0, builder: &builder, budget: &budget)
        builder.assertTerm(initEnc.formula)
        badTerms.append(contentsOf: initEnc.overflowChecks)
        if let typeExpr = spec.typeExpr {
            let typeEnc = try encodeFormulaChecked(typeExpr, spec: spec, step: 0, builder: &builder, budget: &budget)
            builder.assertTerm(typeEnc.formula)
            badTerms.append(contentsOf: typeEnc.overflowChecks)
        }
        let invEnc = try encodeFormulaChecked(spec.invExpr, spec: spec, step: 0, builder: &builder, budget: &budget)
        badTerms.append(contentsOf: invEnc.overflowChecks)
        appendBoundaryChecks(
            variables: spec.module.variables,
            sorts: spec.sorts,
            step: 0,
            builder: &builder,
            into: &badTerms
        )
        guard !badTerms.isEmpty else { return false }
        builder.assertTerm(builder.or(badTerms))
        let (result, _) = try runSolver(script: builder.buildCheckSat(), budget: &budget)
        return result == .sat
    }

    private static func checkInductiveOverflowOrUnbounded(
        spec: ResolvedSpec,
        k: Int,
        frameClauses: Set<Cube>,
        budget: inout Budget
    ) throws(SymbolicError) -> Bool {
        var builder = SymbolicTermBuilder()
        for step in 0 ... k {
            builder.declareStepVariables(variables: spec.module.variables, sorts: spec.sorts, step: step)
        }
        var badTerms: [Int] = []
        for step in 0 ..< k {
            let invEnc = try encodeFormulaChecked(
                spec.invExpr,
                spec: spec,
                step: step,
                builder: &builder,
                budget: &budget
            )
            builder.assertTerm(invEnc.formula)
            badTerms.append(contentsOf: invEnc.overflowChecks)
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
            badTerms.append(contentsOf: nextEnc.overflowChecks)
            appendBoundaryChecks(
                variables: spec.module.variables,
                sorts: spec.sorts,
                step: step,
                builder: &builder,
                into: &badTerms
            )
        }
        let invEnd = try encodeFormulaChecked(spec.invExpr, spec: spec, step: k, builder: &builder, budget: &budget)
        badTerms.append(contentsOf: invEnd.overflowChecks)
        appendBoundaryChecks(
            variables: spec.module.variables,
            sorts: spec.sorts,
            step: k,
            builder: &builder,
            into: &badTerms
        )
        guard !badTerms.isEmpty else { return false }
        builder.assertTerm(builder.or(badTerms))
        let (result, _) = try runSolver(script: builder.buildCheckSat(), budget: &budget)
        return result == .sat
    }

    static func appendBoundaryChecks(
        variables: [String],
        sorts: [String: SymbolicSort],
        step: Int,
        builder: inout SymbolicTermBuilder,
        into out: inout [Int]
    ) {
        for v in variables {
            guard case .signedBV(let w) = sorts[v], w >= 4 else { continue }
            let halfBound: Int64 = w >= 64 ? (Int64(1) << 61) : (Int64(1) << (w - 2))
            let sym = builder.symbol(SymbolicTermBuilder.stepVarName(v, step: step))
            let hi = builder.apply("bvsge", [sym, builder.bvSigned(halfBound, width: w)])
            let lo = builder.apply("bvsle", [sym, builder.bvSigned(-halfBound, width: w)])
            out.append(hi)
            out.append(lo)
        }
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
