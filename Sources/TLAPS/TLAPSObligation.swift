/// A single lowered proof obligation ready for SMT / kernel discharge.
public struct TLAPSObligation: Equatable, Sendable {
    public let theoremName: String
    public let stepRef: String
    public let assumptions: [String]
    public let goal: String
    public let defs: [String]
    public let justification: TLAPSJustification
}
