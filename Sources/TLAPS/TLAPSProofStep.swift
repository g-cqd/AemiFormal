/// A single step inside a TLA+ hierarchical `PROOF` block (`<level>name.`).
public struct TLAPSProofStep: Equatable, Sendable {
    public enum Kind: Equatable, Sendable {
        case claim(statement: String)
        case assumeProve(assumptions: [String], goal: String)
        case suffices(assumptions: [String], goal: String)
        case qed
    }

    public let level: Int
    public let label: String
    public let kind: Kind
    public let justification: TLAPSJustification

    public var stepRef: String { "<\(level)>\(label)" }
}
