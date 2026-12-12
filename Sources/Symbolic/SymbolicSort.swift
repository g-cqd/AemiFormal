public import FormalSAT

/// Sort inferred or configured for a TLA+ state variable in symbolic checking.
public enum SymbolicSort: Hashable, Sendable {
    case bool
    /// Signed two's-complement bit-vector of `width` bits.
    case signedBV(Int)

    public var smtSort: SMTSort {
        switch self {
            case .bool: return .bool
            case .signedBV(let width): return .bitVec(width)
        }
    }
}
