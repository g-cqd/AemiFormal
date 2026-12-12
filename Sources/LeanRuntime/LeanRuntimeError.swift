public import FormalSupport

/// Errors raised by ``LeanRuntime`` primitives and object operations (Roadmap 0021).
public enum LeanRuntimeError: Error, Equatable, Sendable {
    case typeMismatch(expected: String, actual: String)
    case outOfBounds(index: Int, count: Int)
    case divisionByZero
    case unknownPrimitive(String)
    case invalidRef(Int)
    case panic(String)
    case limitExceeded(LimitError)
}
