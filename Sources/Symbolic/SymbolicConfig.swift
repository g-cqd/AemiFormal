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
        self.bitWidth = Self.clampedBitWidth(bitWidth)
        self.maxDepth = maxDepth
        self.simplePath = simplePath
        self.constants = constants
        self.variableSorts = variableSorts
    }

    /// @fc:proof realizes smt2:clampedBitWidth
    /// @fc:spec ensures: result >= 1
    /// @fc:spec ensures: result <= 64
    public static func clampedBitWidth(_ bits: Int) -> Int {
        if bits < 1 { return 1 }
        if bits > 64 { return 64 }
        return bits
    }
}
