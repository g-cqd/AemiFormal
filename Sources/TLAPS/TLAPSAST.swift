/// Leaf justification attached to a TLA+ structured proof step or theorem.
public enum TLAPSJustification: Equatable, Sendable {
    case obvious
    case omitted
    case by(facts: [String], defs: [String])
    case structured
}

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

/// A parsed `THEOREM` / `LEMMA` / `PROPOSITION` / `COROLLARY` with optional structured `PROOF`.
public struct TLAPSTheorem: Equatable, Sendable {
    public let name: String
    public let assumptions: [String]
    public let goal: String
    public let justification: TLAPSJustification
    public let steps: [TLAPSProofStep]
}

/// A single lowered proof obligation ready for SMT / kernel discharge.
public struct TLAPSObligation: Equatable, Sendable {
    public let theoremName: String
    public let stepRef: String
    public let assumptions: [String]
    public let goal: String
    public let defs: [String]
    public let justification: TLAPSJustification
}

/// Verification status of a single ``TLAPSObligation``.
public enum TLAPSObligationStatus: Equatable, Sendable {
    case proved
    case omitted
    case failed(counterexample: [String: String])
}

/// Aggregate report returned by ``TLAPSChecker``.
public struct TLAPSReport: Equatable, Sendable {
    public struct Entry: Equatable, Sendable {
        public let obligation: TLAPSObligation
        public let status: TLAPSObligationStatus
    }

    public let entries: [Entry]

    public var allProved: Bool {
        !entries.isEmpty && entries.allSatisfy { $0.status == .proved }
    }

    public var provedCount: Int { entries.filter { $0.status == .proved }.count }
    public var omittedCount: Int { entries.filter { $0.status == .omitted }.count }
    public var failedCount: Int {
        entries.filter {
            if case .failed = $0.status { return true }
            return false
        }
        .count
    }
}
