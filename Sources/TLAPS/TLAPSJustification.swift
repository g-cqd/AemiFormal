/// Leaf justification attached to a TLA+ structured proof step or theorem.
public enum TLAPSJustification: Equatable, Sendable {
    case obvious
    case omitted
    case by(facts: [String], defs: [String])
    case structured
}
