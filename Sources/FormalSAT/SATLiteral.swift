/// Compact packed propositional literal (`raw = (variable << 1) | (isNegated ? 1 : 0)`).
public struct SATLiteral: Hashable, Sendable, Comparable {
    public let raw: UInt32

    @inlinable
    public init(raw: UInt32) {
        self.raw = raw
    }

    @inlinable
    public init(variable: Int, isNegated: Bool = false) {
        self.raw = (UInt32(variable) << 1) | (isNegated ? 1 : 0)
    }

    @inlinable public var variable: Int { Int(raw >> 1) }
    @inlinable public var isNegated: Bool { (raw & 1) != 0 }
    @inlinable public var negated: SATLiteral { SATLiteral(raw: raw ^ 1) }
    @inlinable public var index: Int { Int(raw) }

    @inlinable
    public static func < (lhs: SATLiteral, rhs: SATLiteral) -> Bool {
        lhs.raw < rhs.raw
    }
}
