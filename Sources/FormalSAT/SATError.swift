public import FormalSupport

/// Errors raised by ``FormalSAT`` during SMT-LIB2 parsing, bit-blasting, or CDCL solving.
public enum SATError: Error, Equatable, Sendable {
    case parseError(String)
    case typeError(String)
    case unsupportedOperator(String)
    case proofVerificationFailed(String)
    case limit(LimitError)
}
