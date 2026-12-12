public import LeanKernel

/// Literal constant in Lean 4 IR.
public enum LeanIRLiteral: Equatable, Sendable {
    case nat(BigNat)
    case string(String)
    case scalar(UInt64)
}
