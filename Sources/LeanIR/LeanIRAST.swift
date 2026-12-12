public import LeanKernel

/// Argument in Lean 4 IR: either a local variable ID or an erased proof/type (`irrelevant`).
public enum LeanIRArg: Equatable, Sendable {
    case variable(Int)
    case irrelevant
}

/// Literal constant in Lean 4 IR.
public enum LeanIRLiteral: Equatable, Sendable {
    case nat(BigNat)
    case string(String)
    case scalar(UInt64)
}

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

/// Case alternative in a `case x of ...` branch.
public struct LeanIRAlt: Equatable, Sendable {
    public let tag: UInt8
    public let body: Int

    public init(tag: UInt8, body: Int) {
        self.tag = tag
        self.body = body
    }
}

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

/// A compiled Lean 4 IR function declaration with a flat `[LeanIRBody]` node arena.
public struct LeanIRDecl: Equatable, Sendable {
    public let name: String
    public let params: [Int]
    public let entry: Int
    public let nodes: [LeanIRBody]

    public init(name: String, params: [Int], entry: Int, nodes: [LeanIRBody]) {
        self.name = name
        self.params = params
        self.entry = entry
        self.nodes = nodes
    }
}

/// Collection of Lean 4 IR declarations executable by ``LeanIRInterpreter``.
public struct LeanIRModule: Equatable, Sendable {
    public private(set) var decls: [String: LeanIRDecl]

    public init(decls: [LeanIRDecl] = []) {
        var map: [String: LeanIRDecl] = [:]
        for d in decls { map[d.name] = d }
        self.decls = map
    }

    public mutating func add(_ decl: LeanIRDecl) {
        decls[decl.name] = decl
    }
}
