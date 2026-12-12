/// Operator precedence interval table supporting overlapping ranges as in TLA+ (Roadmap 0039).
public struct PrecedenceTable: Equatable, Sendable {
    public enum Associativity: Equatable, Sendable {
        case left
        case right
        case nonAssociative
    }

    public struct Entry: Equatable, Sendable {
        public let op: String
        public let low: Int
        public let high: Int
        public let associativity: Associativity

        public init(op: String, low: Int, high: Int, associativity: Associativity = .left) {
            self.op = op
            self.low = min(low, high)
            self.high = max(low, high)
            self.associativity = associativity
        }
    }

    public enum Relation: Equatable, Sendable {
        case reduce
        case shift
        case ambiguous
    }

    private var entries: [String: Entry] = [:]

    public init(_ list: [Entry] = []) {
        for e in list { entries[e.op] = e }
    }

    /// Standard TLA+ overlapping precedence intervals (Lamport, Specifying Systems Table 6).
    public static func tlaStandard() -> PrecedenceTable {
        PrecedenceTable([
            Entry(op: "=>", low: 1, high: 1, associativity: .nonAssociative),
            Entry(op: "<=>", low: 2, high: 2, associativity: .nonAssociative),
            Entry(op: "\\/", low: 3, high: 3, associativity: .left),
            Entry(op: "/\\", low: 3, high: 3, associativity: .left),
            Entry(op: "=", low: 5, high: 5, associativity: .nonAssociative),
            Entry(op: "#", low: 5, high: 5, associativity: .nonAssociative),
            Entry(op: "<", low: 5, high: 5, associativity: .nonAssociative),
            Entry(op: "<=", low: 5, high: 5, associativity: .nonAssociative),
            Entry(op: "+", low: 10, high: 10, associativity: .left),
            Entry(op: "-", low: 11, high: 11, associativity: .left),
            Entry(op: "*", low: 13, high: 13, associativity: .left),
            Entry(op: "\\div", low: 13, high: 13, associativity: .left),
            Entry(op: "^", low: 14, high: 14, associativity: .nonAssociative)
        ])
    }

    public func entry(for op: String) -> Entry? { entries[op] }

    public func compare(stacked lhs: String, incoming rhs: String) -> Relation {
        guard let a = entries[lhs], let b = entries[rhs] else { return .shift }
        if a.op == b.op {
            switch a.associativity {
                case .left: return .reduce
                case .right: return .shift
                case .nonAssociative: return .ambiguous
            }
        }
        if a.low > b.high { return .reduce }
        if a.high < b.low { return .shift }
        return .ambiguous
    }
}
