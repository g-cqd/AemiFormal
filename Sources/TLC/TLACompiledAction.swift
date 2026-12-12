/// Compiled slot-indexed TLA+ `Next` action for zero-dictionary BFS successor generation (Roadmap 0009).
public struct TLACompiledAction: Equatable, Sendable {
    public enum Step: Equatable, Sendable {
        case guardExpr(TLABytecodeProgram)
        case assignEq(slot: Int, expr: TLABytecodeProgram)
        case assignIn(slot: Int, setExpr: TLABytecodeProgram)
        case unchanged([Int])
    }

    public let variableNames: [String]
    public let disjuncts: [[Step]]

    public init(variableNames: [String], disjuncts: [[Step]]) {
        self.variableNames = variableNames
        self.disjuncts = disjuncts
    }
}
