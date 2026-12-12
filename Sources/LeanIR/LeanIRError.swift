public import FormalSupport
public import LeanRuntime

/// Errors raised while parsing or executing Lean 4 IR (Roadmap 0022).
public enum LeanIRError: Error, Equatable, Sendable {
    case syntaxError(String)
    case unknownFunction(String)
    case unknownVariable(Int)
    case unknownJoinPoint(Int)
    case arityMismatch(fn: String, expected: Int, got: Int)
    case unreachableExecuted(fn: String)
    case runtime(LeanRuntimeError)
    case limitExceeded(LimitError)
}
