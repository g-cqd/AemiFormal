public import FormalSupport
public import TLACore

/// Errors raised while lexing, parsing, or translating PlusCal algorithms to TLA+.
public enum PlusCalError: Error, Equatable, Sendable {
    case missingAlgorithm
    case syntaxError(String)
    case missingLabel(String)
    case tlaParseFailed(TLAError)
    case limitExceeded(LimitError)
}
