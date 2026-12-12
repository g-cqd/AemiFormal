/// Configuration for symbolic TLA+ model checking (BMC, 1-step induction, k-induction, IC3/PDR).
public struct SymbolicConfig: Hashable, Sendable {
    public var initName: String
    public var nextName: String
    public var invariantName: String
    public var typeInvariantName: String?
    public var bitWidth: Int
    public var maxDepth: Int
    public var simplePath: Bool
    public var constants: [String: Int]
    public var variableSorts: [String: SymbolicSort]

    public init(
        initName: String = "Init",
        nextName: String = "Next",
        invariantName: String = "Inv",
        typeInvariantName: String? = nil,
        bitWidth: Int = 16,
        maxDepth: Int = 16,
        simplePath: Bool = true,
        constants: [String: Int] = [:],
        variableSorts: [String: SymbolicSort] = [:]
    ) {
        self.initName = initName
        self.nextName = nextName
        self.invariantName = invariantName
        self.typeInvariantName = typeInvariantName
        self.bitWidth = bitWidth
        self.maxDepth = maxDepth
        self.simplePath = simplePath
        self.constants = constants
        self.variableSorts = variableSorts
    }
}
