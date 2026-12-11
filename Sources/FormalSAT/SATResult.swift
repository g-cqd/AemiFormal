/// Result of solving a propositional CNF formula.
public enum SATResult: Equatable, Sendable {
    /// Satisfiable with a total Boolean model indexed by variable id (`0 ..< variableCount`).
    case sat(model: [Bool])
    /// Unsatisfiable, optionally accompanied by a Reverse Unit Propagation (RUP) proof trace.
    case unsat(rupProof: [[SATLiteral]])
}
