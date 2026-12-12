/// Argument in Lean 4 IR: either a local variable ID or an erased proof/type (`irrelevant`).
public enum LeanIRArg: Equatable, Sendable {
    case variable(Int)
    case irrelevant
}
