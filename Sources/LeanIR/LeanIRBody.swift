/// Flat-pool statement / terminator node in a Lean 4 IR function body (zero indirect recursion).
public enum LeanIRBody: Equatable, Sendable {
    case vdecl(varID: Int, expr: LeanIRExpr, next: Int)
    case jdecl(jpID: Int, params: [Int], body: Int, next: Int)
    case set(varID: Int, index: Int, value: LeanIRArg, next: Int)
    case sset(varID: Int, byteOffset: Int, valueVar: Int, size: Int, next: Int)
    case inc(varID: Int, n: Int, next: Int)
    case dec(varID: Int, n: Int, next: Int)
    case del(varID: Int, next: Int)
    case caseSwitch(scrutinee: Int, alts: [LeanIRAlt], defaultBody: Int?)
    case jmp(jpID: Int, args: [LeanIRArg])
    case ret(LeanIRArg)
    case unreachable
}
