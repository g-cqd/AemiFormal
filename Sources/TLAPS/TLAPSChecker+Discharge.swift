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

        // Fast sound path: if the obligation is a pure propositional tautology over its atomic
        // predicates (e.g. `<1>3. QED BY <1>1, <1>2`), it holds unconditionally over mathematical Z!
        if try isPropositionalTautology(exprID: goalDef.body, module: module, budget: &budget) {
            return .proved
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
            let branches = splitImplicationBranches(exprID: goalDef.body, module: module)
            let widths = context.bitWidth >= 64 ? [context.bitWidth] : [context.bitWidth, min(64, context.bitWidth + 4)]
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
                for branch in branches {
                    if let cex = try dischargeBranchAtWidth(
                        premises: branch.premises,
                        conclusion: branch.conclusion,
                        module: module,
                        sorts: wSorts,
                        config: wConfig,
                        budget: &budget
                    ) {
                        return .failed(counterexample: cex)
                    }
                }
            }
            return .proved
        } catch {
            throw .symbolicFailed(error)
        }
    }

    private struct ImplicationBranch {
        let premises: [Int]
        let conclusion: Int
    }

    /// Splits `(A /\ B) => (C /\ (D => E))` into implication leaves `(premises, conclusion)` iteratively.
    private static func splitImplicationBranches(exprID: Int, module: TLAModule) -> [ImplicationBranch] {
        var stack: [ImplicationBranch] = [ImplicationBranch(premises: [], conclusion: exprID)]
        var out: [ImplicationBranch] = []
        while let cur = stack.popLast() {
            switch module.exprs[cur.conclusion] {
                case .binary(.implies, let lhs, let rhs):
                    stack.append(ImplicationBranch(premises: cur.premises + [lhs], conclusion: rhs))
                case .binary(.and, let lhs, let rhs):
                    stack.append(ImplicationBranch(premises: cur.premises, conclusion: rhs))
                    stack.append(ImplicationBranch(premises: cur.premises, conclusion: lhs))
                default:
                    out.append(cur)
            }
        }
        return out
    }

    private static func dischargeBranchAtWidth(
        premises: [Int],
        conclusion: Int,
        module: TLAModule,
        sorts: [String: SymbolicSort],
        config: SymbolicConfig,
        budget: inout Budget
    ) throws(SymbolicError) -> [String: String]? {
        var builder = SymbolicTermBuilder()
        builder.declareStepVariables(variables: module.variables, sorts: sorts, step: 0)
        builder.declareStepVariables(variables: module.variables, sorts: sorts, step: 1)

        var badTerms: [Int] = []
        for prem in premises {
            let enc = try encodeExpr(
                prem,
                module: module,
                sorts: sorts,
                config: config,
                builder: &builder,
                budget: &budget
            )
            builder.assertTerm(enc.formula)
            badTerms.append(contentsOf: enc.overflowChecks)
        }
        let concEnc = try encodeExpr(
            conclusion,
            module: module,
            sorts: sorts,
            config: config,
            builder: &builder,
            budget: &budget
        )
        badTerms.append(builder.not(concEnc.formula))
        badTerms.append(contentsOf: concEnc.overflowChecks)

        let (refs0, refs1) = collectReferencedVariables(exprIDs: premises + [conclusion], module: module)
        if try SymbolicEncoder.hasTruncatedIntegerPredicate(
            exprIDs: premises,
            module: module,
            sorts: sorts,
            config: config,
            budget: &budget
        ) {
            return [
                "_truncated_premise":
                    "premise contains an integer predicate that is UNSAT in signed \(config.bitWidth)-bit domain"
            ]
        }
        if try premisesVacuousInBitWidth(
            premises: premises,
            refs: refs0.union(refs1),
            module: module,
            sorts: sorts,
            config: config,
            budget: &budget
        ) {
            return ["_vacuous_premises": "premises are UNSAT in signed \(config.bitWidth)-bit domain"]
        }
        appendBoundaryChecks(vars: refs0, sorts: sorts, step: 0, builder: &builder, into: &badTerms)
        appendBoundaryChecks(vars: refs1, sorts: sorts, step: 1, builder: &builder, into: &badTerms)

        builder.assertTerm(builder.or(badTerms))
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

    private static func encodeExpr(
        _ exprID: Int,
        module: TLAModule,
        sorts: [String: SymbolicSort],
        config: SymbolicConfig,
        builder: inout SymbolicTermBuilder,
        budget: inout Budget
    ) throws(SymbolicError) -> SymbolicEncoder.EncodeResult {
        let req = SymbolicEncoder.Request(
            exprID: exprID,
            module: module,
            sorts: sorts,
            config: config,
            currentStep: 0,
            nextStep: 1
        )
        return try SymbolicEncoder.encodeChecked(req, builder: &builder, budget: &budget)
    }

    private static func appendBoundaryChecks(
        vars: Set<String>,
        sorts: [String: SymbolicSort],
        step: Int,
        builder: inout SymbolicTermBuilder,
        into out: inout [Int]
    ) {
        for v in vars.sorted() {
            guard case .signedBV(let w) = sorts[v], w >= 4 else { continue }
            let halfBound: Int64 = w >= 64 ? (Int64(1) << 61) : (Int64(1) << (w - 2))
            let sym = builder.symbol(SymbolicTermBuilder.stepVarName(v, step: step))
            out.append(builder.apply("bvsge", [sym, builder.bvSigned(halfBound, width: w)]))
            out.append(builder.apply("bvsle", [sym, builder.bvSigned(-halfBound, width: w)]))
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
