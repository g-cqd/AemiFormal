internal import TLACore

extension TLAPSChecker {
    struct Scope {
        let level: Int
        let ownerRef: String
        var assumptions: [String]
        var goal: String
        var namedFacts: [String: String]
        var closedByQED: Bool
    }

    struct LoweringState {
        let theoremName: String
        var scopes: [Scope]
        var obligations: [TLAPSObligation] = []
    }

    static func lowerStep(
        step: TLAPSProofStep,
        assumes: [String],
        goal: String,
        recordFormula: String,
        hasSubproof: Bool,
        state: inout LoweringState
    ) {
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
                    ownerRef: step.stepRef,
                    assumptions: (state.scopes.last?.assumptions ?? []) + assumes,
                    goal: goal,
                    namedFacts: state.scopes.last?.namedFacts ?? [:],
                    closedByQED: false
                )
            )
        }
        recordFact(ref: step.stepRef, formula: recordFormula, in: &state.scopes, targetLevel: step.level - 1)
    }

    static func lowerSufficesStep(
        step: TLAPSProofStep,
        assumes: [String],
        newGoal: String,
        hasSubproof: Bool,
        state: inout LoweringState
    ) {
        let parentAssumes = state.scopes.last?.assumptions ?? []
        let parentFacts = state.scopes.last?.namedFacts ?? [:]
        let oldGoal = state.scopes.last?.goal ?? ""
        let sufficesGoal = "(\(combineImplication(assumes: assumes, goal: newGoal))) => (\(oldGoal))"
        if !state.scopes.isEmpty {
            state.scopes[state.scopes.count - 1].assumptions.append(contentsOf: assumes)
            state.scopes[state.scopes.count - 1].goal = newGoal
        }
        if !hasSubproof {
            var snap = state.scopes
            if !snap.isEmpty {
                snap[snap.count - 1].assumptions = parentAssumes
                snap[snap.count - 1].goal = oldGoal
            }
            state.obligations.append(
                makeObligation(
                    theorem: state.theoremName,
                    step: step,
                    extraAssumes: [],
                    goal: sufficesGoal,
                    scopes: snap
                )
            )
        } else {
            state.scopes.append(
                Scope(
                    level: step.level,
                    ownerRef: step.stepRef,
                    assumptions: parentAssumes,
                    goal: sufficesGoal,
                    namedFacts: parentFacts,
                    closedByQED: false
                )
            )
        }
    }

    static func makeObligation(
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
            for ref in facts { if let formula = factTable[ref] { citedFacts.append(formula) } }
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

    static func recordFact(ref: String, formula: String, in scopes: inout [Scope], targetLevel: Int) {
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

    static func defsFrom(_ just: TLAPSJustification) -> [String] {
        if case .by(_, let defs) = just { return defs }
        return []
    }
}
