/// Result of a single `(check-sat)` query in an SMT-LIB2 script.
public enum SMTCheckResult: String, Equatable, Sendable {
    case sat
    case unsat
}
