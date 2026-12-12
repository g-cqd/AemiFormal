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
            var builder = SymbolicTermBuilder()
            builder.declareStepVariables(variables: module.variables, sorts: sorts, step: 0)
            builder.declareStepVariables(variables: module.variables, sorts: sorts, step: 1)
            let req = SymbolicEncoder.Request(
                exprID: goalDef.body,
                module: module,
                sorts: sorts,
                config: config,
                currentStep: 0,
                nextStep: 1
            )
            let goalTerm = try SymbolicEncoder.encode(req, builder: &builder, budget: &budget)
            builder.assertTerm(builder.not(goalTerm))

            let (verdict, model) = try SMTSolver.checkModel(script: builder.buildCheckSat(), budget: &budget)
            if verdict == .unsat { return .proved }
            return .failed(counterexample: extractCounterexample(variables: module.variables, model: model))
        } catch let err as SymbolicError {
            throw .symbolicFailed(err)
        } catch let err as SATError {
            throw .symbolicFailed(.solverFailed(err))
        } catch {
            throw .syntaxError("\(error)")
        }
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
