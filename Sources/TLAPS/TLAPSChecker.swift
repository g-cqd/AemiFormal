public import FormalSupport
internal import TLACore

/// Lowers structured TLA+ proofs (TLAPS) into proof obligations and discharges them through
/// ``FormalSAT`` / ``SymbolicEncoder`` (Roadmap 0024).
public enum TLAPSChecker {
    /// Parses and checks every `THEOREM`/`LEMMA` in `source`.
    public static func check(
        source: String,
        bitWidth: Int = 16,
        constants: [String: Int] = [:],
        budget: inout Budget
    ) throws(TLAPSError) -> TLAPSReport {
        let doc = try TLAPSParser.parse(source, budget: &budget)
        let baseModule: TLAModule
        do {
            baseModule = try TLAParser.parse(doc.baseModuleSource, budget: &budget)
        } catch {
            throw .tlaParseFailed(error)
        }

        let obligations = try lowerObligations(theorems: doc.theorems)
        var entries: [TLAPSReport.Entry] = []
        entries.reserveCapacity(obligations.count)

        let ctx = DischargeContext(
            baseSource: doc.baseModuleSource,
            baseModule: baseModule,
            bitWidth: bitWidth,
            constants: constants
        )
        for ob in obligations {
            do { try budget.consumeSteps(operation: "tlaps.check") } catch { throw .limitExceeded(error) }
            let status = try discharge(obligation: ob, context: ctx, budget: &budget)
            entries.append(TLAPSReport.Entry(obligation: ob, status: status))
        }
        return TLAPSReport(entries: entries)
    }

    /// Lowers a list of parsed ``TLAPSTheorem``s into leaf ``TLAPSObligation``s, rejecting any
    /// theorem or subproof scope that exits without a closing `QED` step (F05).
    public static func lowerObligations(theorems: [TLAPSTheorem]) throws(TLAPSError) -> [TLAPSObligation] {
        var obligations: [TLAPSObligation] = []
        for thm in theorems {
            if thm.steps.isEmpty {
                obligations.append(
                    TLAPSObligation(
                        theoremName: thm.name,
                        stepRef: thm.name,
                        assumptions: thm.assumptions,
                        goal: thm.goal,
                        defs: defsFrom(thm.justification),
                        justification: thm.justification
                    )
                )
                continue
            }
            try lowerTheoremSteps(thm, into: &obligations)
        }
        return obligations
    }

    private static func lowerTheoremSteps(
        _ thm: TLAPSTheorem,
        into obligations: inout [TLAPSObligation]
    ) throws(TLAPSError) {
        var state = LoweringState(
            theoremName: thm.name,
            scopes: [
                Scope(
                    level: 0,
                    ownerRef: thm.name,
                    assumptions: thm.assumptions,
                    goal: thm.goal,
                    namedFacts: [:],
                    closedByQED: false
                )
            ]
        )

        for (idx, step) in thm.steps.enumerated() {
            while state.scopes.count > 1 && state.scopes[state.scopes.count - 1].level >= step.level {
                let closed = state.scopes.removeLast()
                guard closed.closedByQED else {
                    throw .syntaxError("proof scope `\(closed.ownerRef)` in `\(thm.name)` exited without QED")
                }
            }
            let hasSubproof = idx + 1 < thm.steps.count && thm.steps[idx + 1].level > step.level

            switch step.kind {
                case .claim(let stmt):
                    lowerStep(
                        step: step,
                        assumes: [],
                        goal: stmt,
                        recordFormula: stmt,
                        hasSubproof: hasSubproof,
                        state: &state
                    )
                case .assumeProve(let assumes, let goal):
                    let fullFormula = combineImplication(assumes: assumes, goal: goal)
                    lowerStep(
                        step: step,
                        assumes: assumes,
                        goal: goal,
                        recordFormula: fullFormula,
                        hasSubproof: hasSubproof,
                        state: &state
                    )
                case .suffices(let assumes, let newGoal):
                    lowerSufficesStep(
                        step: step,
                        assumes: assumes,
                        newGoal: newGoal,
                        hasSubproof: hasSubproof,
                        state: &state
                    )
                case .qed:
                    guard !state.scopes.isEmpty else {
                        throw .syntaxError("unexpected QED step `\(step.stepRef)` in `\(thm.name)`")
                    }
                    let currentGoal = state.scopes[state.scopes.count - 1].goal
                    state.obligations.append(
                        makeObligation(
                            theorem: thm.name,
                            step: step,
                            extraAssumes: [],
                            goal: currentGoal,
                            scopes: state.scopes
                        )
                    )
                    state.scopes[state.scopes.count - 1].closedByQED = true
            }
        }
        while let remaining = state.scopes.popLast() {
            guard remaining.closedByQED else {
                throw .syntaxError("proof scope `\(remaining.ownerRef)` in `\(thm.name)` ended without QED")
            }
        }
        obligations.append(contentsOf: state.obligations)
    }
}
