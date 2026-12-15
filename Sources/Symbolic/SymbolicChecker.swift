internal import FormalSAT
public import FormalSupport
public import TLACore

/// Symbolic TLA+ model checker supporting Bounded Model Checking (BMC), 1-step induction,
/// k-induction, and iterative IC3/PDR over ``FormalSAT`` (Roadmaps 0025 & 0030).
public enum SymbolicChecker {
    struct ResolvedSpec {
        let module: TLAModule
        let config: SymbolicConfig
        let sorts: [String: SymbolicSort]
        let initExpr: Int
        let nextExpr: Int
        let invExpr: Int
        let typeExpr: Int?
    }

    enum BaseCheckResult {
        case safe
        case counterexample([[String: SymbolicValue]])
        case overflowInconclusive
    }

    /// Bounded Model Checking up to `config.maxDepth` transitions.
    /// Rejects wraparound-only counterexamples as `.inconclusive` when signed `bitWidth` arithmetic
    /// overflows along reachable traces (Report #18 §3).
    public static func checkBMC(
        module: TLAModule,
        config: SymbolicConfig = SymbolicConfig(),
        budget: inout Budget
    ) throws(SymbolicError) -> SymbolicResult {
        let spec = try resolve(module: module, config: config, budget: &budget)
        for k in 0 ... config.maxDepth {
            do { try budget.consumeSteps(operation: "symbolic.check") } catch { throw .limitExceeded(error) }
            switch try checkBase(spec: spec, depth: k, budget: &budget) {
                case .safe: continue
                case .counterexample(let trace): return .counterexample(trace: trace, depth: k)
                case .overflowInconclusive:
                    return .inconclusive(
                        depth: k,
                        reason: "signed \(config.bitWidth)-bit arithmetic overflows along reachable trace at depth \(k)"
                    )
            }
        }
        return .boundedSafe(depth: config.maxDepth)
    }

    /// One-step inductive invariant check (`Init => Inv` and `Inv /\ Next => Inv'`).
    /// Also checks that `Init` and `Inv /\ Next` never overflow the signed `bitWidth` arithmetic
    /// range; if overflow is reachable within the inductive hypothesis, returns `.inconclusive` (F15).
    public static func checkInductive(
        module: TLAModule,
        config: SymbolicConfig = SymbolicConfig(),
        budget: inout Budget
    ) throws(SymbolicError) -> SymbolicResult {
        let spec = try resolve(module: module, config: config, budget: &budget)
        switch try checkBase(spec: spec, depth: 0, budget: &budget) {
            case .safe: break
            case .counterexample(let trace): return .counterexample(trace: trace, depth: 0)
            case .overflowInconclusive:
                return .inconclusive(
                    depth: 0,
                    reason: "signed \(config.bitWidth)-bit arithmetic overflows in Init/Inv at depth 0"
                )
        }
        if try checkStepOverflow(spec: spec, k: 1, budget: &budget) {
            return .inconclusive(
                depth: 1,
                reason: "signed \(config.bitWidth)-bit arithmetic can overflow under Inv /\\ Next"
            )
        }
        if try checkStep(spec: spec, k: 1, budget: &budget) {
            return .proved(method: .inductive, depth: 1, lemmas: 0)
        }
        return .inconclusive(depth: 1, reason: "invariant is not 1-step inductive")
    }

    /// k-Induction up to `config.maxDepth`, proving safety when the k-step inductive hypothesis
    /// closes (with optional simple-path constraints) and no signed `bitWidth` overflow occurs (F15).
    public static func checkKInduction(
        module: TLAModule,
        config: SymbolicConfig = SymbolicConfig(),
        budget: inout Budget
    ) throws(SymbolicError) -> SymbolicResult {
        let spec = try resolve(module: module, config: config, budget: &budget)
        for k in 1 ... max(1, config.maxDepth) {
            do { try budget.consumeSteps(operation: "symbolic.check") } catch { throw .limitExceeded(error) }
            switch try checkBase(spec: spec, depth: k - 1, budget: &budget) {
                case .safe: break
                case .counterexample(let trace): return .counterexample(trace: trace, depth: k - 1)
                case .overflowInconclusive:
                    return .inconclusive(
                        depth: k - 1,
                        reason: "signed \(config.bitWidth)-bit arithmetic overflows at depth \(k - 1)"
                    )
            }
            if try checkStep(spec: spec, k: k, budget: &budget) {
                if try checkStepOverflow(spec: spec, k: k, budget: &budget) {
                    return .inconclusive(
                        depth: k,
                        reason: "signed \(config.bitWidth)-bit arithmetic can overflow under \(k)-step hypothesis"
                    )
                }
                return .proved(method: .kInduction, depth: k, lemmas: 0)
            }
        }
        return .inconclusive(depth: config.maxDepth, reason: "k-induction did not close within maxDepth")
    }

    static func resolve(
        module: TLAModule,
        config: SymbolicConfig,
        budget: inout Budget
    ) throws(SymbolicError) -> ResolvedSpec {
        guard let initDef = module.definitions[config.initName] else {
            throw .missingDefinition(config.initName)
        }
        guard let nextDef = module.definitions[config.nextName] else {
            throw .missingDefinition(config.nextName)
        }
        guard let invDef = module.definitions[config.invariantName] else {
            throw .missingDefinition(config.invariantName)
        }
        let typeExpr: Int?
        if let name = config.typeInvariantName {
            guard let def = module.definitions[name] else { throw .missingDefinition(name) }
            typeExpr = def.body
        } else {
            typeExpr = nil
        }
        let sorts = try SymbolicTypeInference.inferSorts(module: module, config: config, budget: &budget)
        return ResolvedSpec(
            module: module,
            config: config,
            sorts: sorts,
            initExpr: initDef.body,
            nextExpr: nextDef.body,
            invExpr: invDef.body,
            typeExpr: typeExpr
        )
    }

    static func encodeFormula(
        _ exprID: Int,
        spec: ResolvedSpec,
        step: Int,
        builder: inout SymbolicTermBuilder,
        budget: inout Budget
    ) throws(SymbolicError) -> Int {
        let req = SymbolicEncoder.Request(
            exprID: exprID,
            module: spec.module,
            sorts: spec.sorts,
            config: spec.config,
            currentStep: step,
            nextStep: step + 1
        )
        return try SymbolicEncoder.encode(req, builder: &builder, budget: &budget)
    }

    private static func checkStep(
        spec: ResolvedSpec,
        k: Int,
        budget: inout Budget
    ) throws(SymbolicError) -> Bool {
        var builder = SymbolicTermBuilder()
        for step in 0 ... k {
            builder.declareStepVariables(variables: spec.module.variables, sorts: spec.sorts, step: step)
        }
        for step in 0 ..< k {
            builder.assertTerm(
                try encodeFormula(spec.invExpr, spec: spec, step: step, builder: &builder, budget: &budget)
            )
            if let typeExpr = spec.typeExpr {
                builder.assertTerm(
                    try encodeFormula(typeExpr, spec: spec, step: step, builder: &builder, budget: &budget)
                )
            }
            builder.assertTerm(
                try encodeFormula(spec.nextExpr, spec: spec, step: step, builder: &builder, budget: &budget)
            )
        }
        if spec.config.simplePath && k > 1 {
            for i in 0 ..< k {
                for j in (i + 1) ..< k {
                    builder.assertTerm(
                        statesDiffer(variables: spec.module.variables, stepA: i, stepB: j, builder: &builder)
                    )
                }
            }
        }
        let badInv = try encodeFormula(spec.invExpr, spec: spec, step: k, builder: &builder, budget: &budget)
        builder.assertTerm(builder.not(badInv))

        let (result, _) = try runSolver(script: builder.buildCheckSat(), budget: &budget)
        return result == .unsat
    }

    private static func statesDiffer(
        variables: [String],
        stepA: Int,
        stepB: Int,
        builder: inout SymbolicTermBuilder
    ) -> Int {
        let diffs = variables.map { name in
            builder.not(builder.eq(builder.stateVar(name, step: stepA), builder.stateVar(name, step: stepB)))
        }
        return builder.or(diffs)
    }

    static func runSolver(
        script: SMTScript,
        budget: inout Budget
    ) throws(SymbolicError) -> (SMTCheckResult, [String: SMTModelValue]) {
        do {
            return try SMTSolver.checkModel(script: script, budget: &budget)
        } catch {
            throw .solverFailed(error)
        }
    }

    static func extractState(
        model: [String: SMTModelValue],
        variables: [String],
        sorts: [String: SymbolicSort],
        step: Int
    ) -> [String: SymbolicValue] {
        var state: [String: SymbolicValue] = [:]
        for name in variables {
            let key = SymbolicTermBuilder.stepVarName(name, step: step)
            switch (sorts[name] ?? .signedBV(16), model[key]) {
                case (.bool, .bool(let b)): state[name] = .bool(b)
                case (.signedBV, let val?): state[name] = .int(val.signedInt64 ?? 0)
                case (.bool, _): state[name] = .bool(false)
                case (.signedBV, nil): state[name] = .int(0)
            }
        }
        return state
    }

    static func extractTrace(
        model: [String: SMTModelValue],
        variables: [String],
        sorts: [String: SymbolicSort],
        steps: Int
    ) -> [[String: SymbolicValue]] {
        (0 ..< steps).map { extractState(model: model, variables: variables, sorts: sorts, step: $0) }
    }
}
