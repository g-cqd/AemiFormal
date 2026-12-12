/// Concrete state variable assignment extracted from a symbolic counterexample trace.
public enum SymbolicValue: Hashable, Sendable, CustomStringConvertible {
    case bool(Bool)
    case int(Int64)

    public var description: String {
        switch self {
            case .bool(let b): return b ? "TRUE" : "FALSE"
            case .int(let n): return "\(n)"
        }
    }
}
