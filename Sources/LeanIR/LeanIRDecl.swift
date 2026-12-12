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
