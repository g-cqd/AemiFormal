/// Arena-indexed SMT-LIB2 term (zero recursion, ADR-0003).
public enum SMTTerm: Hashable, Sendable {
    case boolLit(Bool)
    /// Constant bit-vector stored LSB-first.
    case bvLit([Bool])
    case symbol(String)
    /// Operator application (`op` plus optional integer indices for `(_ op i0 i1)`).
    case apply(op: String, indices: [Int], args: [Int])
    case letExpr(bindings: [(String, Int)], body: Int)
    /// Constant array `((as const (Array Index Element)) value)`.
    case constArray(index: SMTSort.ScalarSort, element: SMTSort.ScalarSort, value: Int)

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
            case (.constArray(let i1, let e1, let v1), .constArray(let i2, let e2, let v2)):
                return i1 == i2 && e1 == e2 && v1 == v2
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
            case .constArray(let idx, let elem, let val):
                hasher.combine(5)
                hasher.combine(idx)
                hasher.combine(elem)
                hasher.combine(val)
        }
    }

    func equalLiteral(_ other: SMTTerm) -> Bool? {
        switch (self, other) {
            case (.boolLit, .boolLit): self == other
            case (.bvLit(let a), .bvLit(let b)): a.count == b.count ? a == b : nil
            default: nil
        }
    }
}
