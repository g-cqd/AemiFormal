public import FormalSupport
public import Symbolic
public import TLACore

/// Errors raised while parsing or checking structured TLA+ proofs (TLAPS, Roadmap 0024).
public enum TLAPSError: Error, Equatable, Sendable {
    case syntaxError(String)
    case tlaParseFailed(TLAError)
    case symbolicFailed(SymbolicError)
    case limitExceeded(LimitError)
}
