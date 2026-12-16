/// A Lean 4 universe level stored in a flat arena (indexed by `Int`).
public enum LeanLevel: Hashable, Sendable {
    case zero
    case succ(Int)
    case max(Int, Int)
    case imax(Int, Int)
    case param(String)

    public static func == (lhs: LeanLevel, rhs: LeanLevel) -> Bool {
        switch (lhs, rhs) {
            case (.zero, .zero): true
            case (.succ(let a), .succ(let b)): a == b
            case (.max(let a1, let a2), .max(let b1, let b2)): a1 == b1 && a2 == b2
            case (.imax(let a1, let a2), .imax(let b1, let b2)): a1 == b1 && a2 == b2
            case (.param(let a), .param(let b)): leanExactStringEquals(a, b)
            default: false
        }
    }

    public func hash(into hasher: inout Hasher) {
        switch self {
            case .zero: hasher.combine(UInt8(0))
            case .succ(let a):
                hasher.combine(UInt8(1))
                hasher.combine(a)
            case .max(let a, let b):
                hasher.combine(UInt8(2))
                hasher.combine(a)
                hasher.combine(b)
            case .imax(let a, let b):
                hasher.combine(UInt8(3))
                hasher.combine(a)
                hasher.combine(b)
            case .param(let name):
                hasher.combine(UInt8(4))
                leanHashExactString(name, into: &hasher)
        }
    }

    /// Computes `max(a, b)` for concrete universe offsets (verified by `fcheck verify`).
    /// @fc:proof realizes smt2:levelMax
    /// @fc:spec requires: a >= 0
    /// @fc:spec requires: b >= 0
    /// @fc:spec ensures: result >= a
    /// @fc:spec ensures: result >= b
    /// @fc:spec ensures: result == a || result == b
    public static func levelMax(_ a: Int, _ b: Int) -> Int {
        if a >= b {
            return a
        }
        return b
    }

    /// Computes impredicative `imax(a, b)` for concrete universe offsets (`0` when `b == 0`, else `max(a, b)`).
    /// @fc:proof realizes smt2:levelIMax
    /// @fc:spec requires: a >= 0
    /// @fc:spec requires: b >= 0
    /// @fc:spec ensures: implies(b == 0, result == 0)
    /// @fc:spec ensures: implies(b > 0, result >= a && result >= b)
    public static func levelIMax(_ a: Int, _ b: Int) -> Int {
        if b == 0 {
            return 0
        }
        if a >= b {
            return a
        }
        return b
    }

    /// Computes `succ` universe offset safely below `Int.max`.
    /// @fc:proof realizes smt2:levelSucc
    /// @fc:spec requires: level >= 0
    /// @fc:spec requires: level < Int.max
    /// @fc:spec ensures: result == level + 1
    /// @fc:spec ensures: result > level
    public static func levelSucc(_ level: Int) -> Int {
        level + 1
    }
}
