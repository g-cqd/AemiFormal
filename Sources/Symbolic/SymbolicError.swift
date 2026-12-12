public import FormalSAT
public import FormalSupport

/// Errors emitted during symbolic TLA+ encoding, type inference, or SMT checking.
public enum SymbolicError: Error, Equatable, Sendable {
    case missingDefinition(String)
    case unsupportedExpression(String)
    case typeMismatch(String)
    case solverFailed(SATError)
    case limitExceeded(LimitError)
}
