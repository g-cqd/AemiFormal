public import FormalSupport
internal import TLACore

/// Lowers structured TLA+ proofs (TLAPS) into proof obligations and discharges them through
/// ``FormalSAT`` / ``SymbolicEncoder`` (Roadmap 0024).
public enum TLAPSChecker {
    private struct Scope {
        let level: Int
        var assumptions: [String]
        var goal: String
        var namedFacts: [String: String]
    }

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

        let obligations = lowerObligations(theorems: doc.theorems)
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

    /// Lowers a list of parsed ``TLAPSTheorem``s into leaf ``TLAPSObligation``s.
    public static func lowerObligations(theorems: [TLAPSTheorem]) -> [TLAPSObligation] {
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
            lowerTheoremSteps(thm, into: &obligations)
        }
        return obligations
    }

    private struct LoweringState {
        let theoremName: String
        var scopes: [Scope]
        var obligations: [TLAPSObligation] = []
    }

    private static func lowerTheoremSteps(_ thm: TLAPSTheorem, into obligations: inout [TLAPSObligation]) {
        var state = LoweringState(
            theoremName: thm.name,
            scopes: [Scope(level: 0, assumptions: thm.assumptions, goal: thm.goal, namedFacts: [:])]
        )

        for (idx, step) in thm.steps.enumerated() {
            while state.scopes.count > 1 && state.scopes[state.scopes.count - 1].level >= step.level {
                state.scopes.removeLast()
            }
            let hasSubproof = idx + 1 < thm.steps.count && thm.steps[idx + 1].level > step.level

            switch step.kind {
                case .claim(let stmt):
                    lowerClaimStep(step: step, stmt: stmt, hasSubproof: hasSubproof, state: &state)
                case .assumeProve(let assumes, let goal):
                    lowerAssumeProveStep(
                        step: step,
                        assumes: assumes,
                        goal: goal,
                        hasSubproof: hasSubproof,
                        state: &state
                    )
                case .suffices(let assumes, let newGoal):
                    let oldGoal = state.scopes.last?.goal ?? thm.goal
                    let sufficesGoal = "(\(combineImplication(assumes: assumes, goal: newGoal))) => (\(oldGoal))"
                    if !hasSubproof {
                        state.obligations.append(
                            makeObligation(
                                theorem: thm.name,
                                step: step,
                                extraAssumes: [],
                                goal: sufficesGoal,
                                scopes: state.scopes
                            )
                        )
                    }
                    if !state.scopes.isEmpty {
                        state.scopes[state.scopes.count - 1].assumptions.append(contentsOf: assumes)
                        state.scopes[state.scopes.count - 1].goal = newGoal
                    }
                case .qed:
                    let currentGoal = state.scopes.last?.goal ?? thm.goal
                    state.obligations.append(
                        makeObligation(
                            theorem: thm.name,
                            step: step,
                            extraAssumes: [],
                            goal: currentGoal,
                            scopes: state.scopes
                        )
                    )
            }
        }
        obligations.append(contentsOf: state.obligations)
    }

    private static func lowerClaimStep(
        step: TLAPSProofStep,
        stmt: String,
        hasSubproof: Bool,
        state: inout LoweringState
    ) {
        if !hasSubproof {
            state.obligations.append(
                makeObligation(
                    theorem: state.theoremName,
                    step: step,
                    extraAssumes: [],
                    goal: stmt,
                    scopes: state.scopes
                )
            )
        } else {
            state.scopes.append(
                Scope(
                    level: step.level,
                    assumptions: state.scopes.last?.assumptions ?? [],
                    goal: stmt,
                    namedFacts: state.scopes.last?.namedFacts ?? [:]
                )
            )
        }
        recordFact(ref: step.stepRef, formula: stmt, in: &state.scopes, targetLevel: step.level - 1)
    }

    private static func lowerAssumeProveStep(
        step: TLAPSProofStep,
        assumes: [String],
        goal: String,
        hasSubproof: Bool,
        state: inout LoweringState
    ) {
        let fullFormula = combineImplication(assumes: assumes, goal: goal)
        if !hasSubproof {
            state.obligations.append(
                makeObligation(
                    theorem: state.theoremName,
                    step: step,
                    extraAssumes: assumes,
                    goal: goal,
                    scopes: state.scopes
                )
            )
        } else {
            state.scopes.append(
                Scope(
                    level: step.level,
                    assumptions: (state.scopes.last?.assumptions ?? []) + assumes,
                    goal: goal,
                    namedFacts: state.scopes.last?.namedFacts ?? [:]
                )
            )
        }
        recordFact(ref: step.stepRef, formula: fullFormula, in: &state.scopes, targetLevel: step.level - 1)
    }

    private static func makeObligation(
        theorem: String,
        step: TLAPSProofStep,
        extraAssumes: [String],
        goal: String,
        scopes: [Scope]
    ) -> TLAPSObligation {
        let baseAssumes = scopes.last?.assumptions ?? []
        var citedFacts: [String] = []
        if case .by(let facts, _) = step.justification {
            let factTable = scopes.last?.namedFacts ?? [:]
            for ref in facts {
                if let formula = factTable[ref] {
                    citedFacts.append(formula)
                }
            }
        }
        return TLAPSObligation(
            theoremName: theorem,
            stepRef: step.stepRef,
            assumptions: baseAssumes + extraAssumes + citedFacts,
            goal: goal,
            defs: defsFrom(step.justification),
            justification: step.justification
        )
    }

    private static func recordFact(ref: String, formula: String, in scopes: inout [Scope], targetLevel: Int) {
        for i in stride(from: scopes.count - 1, through: 0, by: -1) where scopes[i].level <= targetLevel {
            scopes[i].namedFacts[ref] = formula
            break
        }
    }

    static func combineImplication(assumes: [String], goal: String) -> String {
        if assumes.isEmpty { return goal }
        let lhs = assumes.map { "(\($0))" }.joined(separator: " /\\ ")
        return "(\(lhs)) => (\(goal))"
    }

    private static func defsFrom(_ just: TLAPSJustification) -> [String] {
        if case .by(_, let defs) = just { return defs }
        return []
    }
}
