public import TLACore

/// Single instruction in a compiled ``TLABytecodeProgram`` (Roadmap 0009).
public enum TLABytecodeOp: Equatable, Sendable {
    public enum IterKind: Equatable, Sendable {
        case exists
        case forall
        case choose
        case setFilter
        case funcBuild
    }

    case pushConst(Int)
    case loadVar(Int)
    case loadPrimed(Int)
    case loadLocal(Int)
    case storeLocal(Int)
    case pop
    case unary(TLAExpr.UnaryOp)
    case binary(TLAExpr.BinaryOp)
    case jump(Int)
    case jumpIfFalse(Int)
    case jumpIfFalseKeep(Int)
    case jumpIfTrueKeep(Int)
    case makeSet(Int)
    case makeTuple(Int)
    case makeRecord([String])
    case makeFuncSet
    case funcApply
    case funcExcept
    case fieldAccess(String)
    case iterBegin(kind: IterKind, localSlot: Int, endTarget: Int)
    case iterStep(bodyTarget: Int)
    case callBuiltin(name: String, argCount: Int)
    case evalError(String)
    case halt
}
