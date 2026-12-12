/// Pure or heap-allocating right-hand side of a `let x := expr` binding in Lean 4 IR.
public enum LeanIRExpr: Equatable, Sendable {
    case ctor(tag: UInt8, args: [LeanIRArg], scalarSize: Int)
    case proj(index: Int, varID: Int)
    case sproj(byteOffset: Int, size: Int, varID: Int)
    case fap(fn: String, args: [LeanIRArg])
    case pap(fn: String, args: [LeanIRArg])
    case ap(fnVar: Int, args: [LeanIRArg])
    case lit(LeanIRLiteral)
    case box(varID: Int)
    case unbox(varID: Int)
    case isShared(varID: Int)
    case reset(varID: Int)
    case reuse(slotVar: Int, tag: UInt8, args: [LeanIRArg], scalarSize: Int)
}
