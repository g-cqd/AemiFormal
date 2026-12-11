/// SMT-LIB2 sort for `QF_BV`.
public enum SMTSort: Hashable, Sendable {
    case bool
    case bitVec(Int)
}

/// Arena-indexed SMT-LIB2 term (zero recursion, ADR-0003).
public enum SMTTerm: Hashable, Sendable {
    case boolLit(Bool)
    /// Constant bit-vector stored LSB-first.
    case bvLit([Bool])
    case symbol(String)
    /// Operator application (`op` plus optional integer indices for `(_ op i0 i1)`).
    case apply(op: String, indices: [Int], args: [Int])
    case letExpr(bindings: [(String, Int)], body: Int)

    public static func == (lhs: SMTTerm, rhs: SMTTerm) -> Bool {
        switch (lhs, rhs) {
            case (.boolLit(let a), .boolLit(let b)): return a == b
            case (.bvLit(let a), .bvLit(let b)): return a == b
            case (.symbol(let a), .symbol(let b)): return a == b
            case (.apply(let o1, let i1, let a1), .apply(let o2, let i2, let a2)):
                return o1 == o2 && i1 == i2 && a1 == a2
            case (.letExpr(let b1, let body1), .letExpr(let b2, let body2)):
                guard body1 == body2, b1.count == b2.count else { return false }
                for (p1, p2) in zip(b1, b2) where p1.0 != p2.0 || p1.1 != p2.1 { return false }
                return true
            default: return false
        }
    }

    public func hash(into hasher: inout Hasher) {
        switch self {
            case .boolLit(let v):
                hasher.combine(0)
                hasher.combine(v)
            case .bvLit(let bits):
                hasher.combine(1)
                hasher.combine(bits)
            case .symbol(let name):
                hasher.combine(2)
                hasher.combine(name)
            case .apply(let op, let indices, let args):
                hasher.combine(3)
                hasher.combine(op)
                hasher.combine(indices)
                hasher.combine(args)
            case .letExpr(let bindings, let body):
                hasher.combine(4)
                for (name, id) in bindings {
                    hasher.combine(name)
                    hasher.combine(id)
                }
                hasher.combine(body)
        }
    }
}

/// Top-level SMT-LIB2 command.
public enum SMTCommand: Equatable, Sendable {
    case setLogic(String)
    case declareConst(name: String, sort: SMTSort)
    case assert(term: Int)
    case push(Int)
    case pop(Int)
    case checkSat
}

/// Parsed SMT-LIB2 script with a hash-consed term arena.
public struct SMTScript: Sendable {
    public var commands: [SMTCommand]
    public var terms: [SMTTerm]

    public init(commands: [SMTCommand] = [], terms: [SMTTerm] = []) {
        self.commands = commands
        self.terms = terms
    }
}

/// Result of a single `(check-sat)` query in an SMT-LIB2 script.
public enum SMTCheckResult: String, Equatable, Sendable {
    case sat
    case unsat
}
