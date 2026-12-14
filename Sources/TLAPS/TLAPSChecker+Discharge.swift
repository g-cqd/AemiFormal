internal import FormalSAT
internal import FormalSupport
internal import Symbolic
internal import TLACore

extension TLAPSChecker {
    struct DischargeContext {
        let baseSource: String
        let baseModule: TLAModule
        let bitWidth: Int
        let constants: [String: Int]
    }

    static func discharge(
        obligation: TLAPSObligation,
        context: DischargeContext,
        budget: inout Budget
    ) throws(TLAPSError) -> TLAPSObligationStatus {
        if obligation.justification == .omitted { return .omitted }

        let formula = combineImplication(assumes: obligation.assumptions, goal: obligation.goal)
        let synthetic = injectObligation(baseSource: context.baseSource, formula: formula)
        let module: TLAModule
        do {
            module = try TLAParser.parse(synthetic, budget: &budget)
        } catch {
            throw .tlaParseFailed(error)
        }
        guard let goalDef = module.definitions["__TLAPS_GOAL"] else {
            throw .syntaxError("failed to synthesize obligation goal")
        }

        let config = SymbolicConfig(
            initName: "__TLAPS_GOAL",
            nextName: "__TLAPS_GOAL",
            invariantName: "__TLAPS_GOAL",
            bitWidth: context.bitWidth,
            constants: context.constants
        )
        do {
            var sorts = try SymbolicTypeInference.inferSorts(module: module, config: config, budget: &budget)
            for v in context.baseModule.variables where sorts[v] == nil {
                sorts[v] = .signedBV(context.bitWidth)
            }
            // Check 1: verify at `bitWidth` AND check that no arithmetic overflow occurs under the
            // obligation's premises; Check 2: widen by +1 bit (`min(64, bitWidth + 1)`) so any
            // theorem that relies on finite-domain endpoints (e.g. `x <= 32767` or `x * 65536 = 0`)
            // fails at the wider width instead of falsely proving over mathematical integers (F15).
            let widths = [context.bitWidth, min(64, context.bitWidth + 2)]
            for width in widths {
                var wSorts: [String: SymbolicSort] = [:]
                for (k, v) in sorts {
                    wSorts[k] = v == .bool ? .bool : .signedBV(width)
                }
                let wConfig = SymbolicConfig(
                    initName: "__TLAPS_GOAL",
                    nextName: "__TLAPS_GOAL",
                    invariantName: "__TLAPS_GOAL",
                    bitWidth: width,
                    constants: context.constants
                )
                if let cex = try dischargeAtWidth(
                    goalExprID: goalDef.body,
                    module: module,
                    sorts: wSorts,
                    config: wConfig,
                    budget: &budget
                ) {
                    return .failed(counterexample: cex)
                }
            }
            return .proved
        } catch {
            throw .symbolicFailed(error)
        }
    }

    private static func dischargeAtWidth(
        goalExprID: Int,
        module: TLAModule,
        sorts: [String: SymbolicSort],
        config: SymbolicConfig,
        budget: inout Budget
    ) throws(SymbolicError) -> [String: String]? {
        var builder = SymbolicTermBuilder()
        builder.declareStepVariables(variables: module.variables, sorts: sorts, step: 0)
        builder.declareStepVariables(variables: module.variables, sorts: sorts, step: 1)
        let req = SymbolicEncoder.Request(
            exprID: goalExprID,
            module: module,
            sorts: sorts,
            config: config,
            currentStep: 0,
            nextStep: 1
        )
        let encoded = try SymbolicEncoder.encodeChecked(req, builder: &builder, budget: &budget)
        var clauses = [builder.not(encoded.formula)]
        clauses.append(contentsOf: encoded.overflowChecks)
        builder.assertTerm(builder.or(clauses))
        let (verdict, model): (SMTCheckResult, [String: SMTModelValue])
        do {
            (verdict, model) = try SMTSolver.checkModel(script: builder.buildCheckSat(), budget: &budget)
        } catch {
            throw .solverFailed(error)
        }
        if verdict != .unsat {
            return extractCounterexample(variables: module.variables, model: model)
        }
        return nil
    }

    private static func extractCounterexample(
        variables: [String],
        model: [String: SMTModelValue]
    ) -> [String: String] {
        var cex: [String: String] = [:]
        for v in variables {
            let k0 = SymbolicTermBuilder.stepVarName(v, step: 0)
            if let val = model[k0] { cex[v] = formatValue(val) }
            let k1 = SymbolicTermBuilder.stepVarName(v, step: 1)
            if let val = model[k1] { cex["\(v)'"] = formatValue(val) }
        }
        return cex
    }

    private static func injectObligation(baseSource: String, formula: String) -> String {
        let defLine = "\n__TLAPS_GOAL == \(formula)\n"
        if let endIdx = TLAPSParser.findSubstring("====", in: baseSource) {
            return String(baseSource[..<endIdx]) + defLine + String(baseSource[endIdx...])
        }
        return baseSource + defLine
    }

    private static func formatValue(_ val: SMTModelValue) -> String {
        switch val {
            case .bool(let b): return b ? "TRUE" : "FALSE"
            case .bv: return "\(val.signedInt64 ?? 0)"
        }
    }
}
