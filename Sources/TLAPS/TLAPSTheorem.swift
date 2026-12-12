/// A parsed `THEOREM` / `LEMMA` / `PROPOSITION` / `COROLLARY` with optional structured `PROOF`.
public struct TLAPSTheorem: Equatable, Sendable {
    public let name: String
    public let assumptions: [String]
    public let goal: String
    public let justification: TLAPSJustification
    public let steps: [TLAPSProofStep]
}
