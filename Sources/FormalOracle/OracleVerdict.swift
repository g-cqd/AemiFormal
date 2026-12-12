/// Normalized verification verdict returned by any oracle tool (Roadmap 0043).
public enum OracleVerdict: Equatable, Sendable {
    case ok
    case invariantViolated(name: String)
    case deadlock
    case livenessViolated(name: String)
    case sat
    case unsat
    case unknown
    case parseError(String)
    case timeout
    case toolUnavailable(String)

    /// Returns `true` when this verdict represents a specification violation (expected for `.buggy.cfg` controls).
    public var isViolation: Bool {
        switch self {
            case .invariantViolated, .deadlock, .livenessViolated: true
            default: false
        }
    }
}
