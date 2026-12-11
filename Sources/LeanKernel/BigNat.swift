/// Arbitrary-precision non-negative integer (`Nat`) for Lean 4 kernel literals (`2^64` and beyond).
///
/// Stored as little-endian base-`2^64` limbs with canonical no-leading-zero invariant (`0 == []`).
public struct BigNat: Hashable, Comparable, Sendable, ExpressibleByIntegerLiteral {
    /// Canonical little-endian `2^64` limbs (`[]` represents `0`).
    public private(set) var limbs: [UInt64]

    public static let zero = BigNat(limbs: [])
    public static let one = BigNat(limbs: [1])

    public init(_ value: UInt64) {
        self.limbs = value == 0 ? [] : [value]
    }

    public init(integerLiteral value: UInt64) {
        self.init(value)
    }

    init(rawLimbs: [UInt64]) {
        var trimmed = rawLimbs
        while trimmed.last == 0 { trimmed.removeLast() }
        self.limbs = trimmed
    }

    private init(limbs: [UInt64]) {
        self.init(rawLimbs: limbs)
    }

    /// Parses a non-empty ASCII decimal string (e.g. `"18446744073709551616"`).
    public init?(decimalString: String) {
        guard !decimalString.isEmpty else { return nil }
        var acc = BigNat.zero
        for b in decimalString.utf8 {
            guard b >= 0x30 && b <= 0x39 else { return nil }
            acc = acc.mulAddSmall(10, add: UInt64(b - 0x30))
        }
        self = acc
    }

    public var isZero: Bool { limbs.isEmpty }

    public var uint64Value: UInt64? {
        if limbs.isEmpty { return 0 }
        return limbs.count == 1 ? limbs[0] : nil
    }

    public func succ() -> BigNat { add(.one) }

    public func pred() -> BigNat { sub(.one) }

    public static func < (lhs: BigNat, rhs: BigNat) -> Bool {
        if lhs.limbs.count != rhs.limbs.count { return lhs.limbs.count < rhs.limbs.count }
        for i in stride(from: lhs.limbs.count - 1, through: 0, by: -1) where lhs.limbs[i] != rhs.limbs[i] {
            return lhs.limbs[i] < rhs.limbs[i]
        }
        return false
    }

    public func add(_ other: BigNat) -> BigNat {
        let count = max(limbs.count, other.limbs.count)
        var out: [UInt64] = []
        out.reserveCapacity(count + 1)
        var carry: UInt64 = 0
        for i in 0 ..< count {
            let a: UInt64 = i < limbs.count ? limbs[i] : 0
            let b: UInt64 = i < other.limbs.count ? other.limbs[i] : 0
            let (s1, c1) = a.addingReportingOverflow(b)
            let (s2, c2) = s1.addingReportingOverflow(carry)
            out.append(s2)
            carry = (c1 ? 1 : 0) + (c2 ? 1 : 0)
        }
        if carry > 0 { out.append(carry) }
        return BigNat(limbs: out)
    }

    /// Truncating subtraction (`Nat.sub` semantics: returns `0` when `self <= other`).
    public func sub(_ other: BigNat) -> BigNat {
        guard self > other else { return .zero }
        var out: [UInt64] = []
        out.reserveCapacity(limbs.count)
        var borrow: UInt64 = 0
        for i in 0 ..< limbs.count {
            let a = limbs[i]
            let b: UInt64 = i < other.limbs.count ? other.limbs[i] : 0
            let (d1, b1) = a.subtractingReportingOverflow(b)
            let (d2, b2) = d1.subtractingReportingOverflow(borrow)
            out.append(d2)
            borrow = (b1 ? 1 : 0) + (b2 ? 1 : 0)
        }
        return BigNat(limbs: out)
    }

    public func mul(_ other: BigNat) -> BigNat {
        if isZero || other.isZero { return .zero }
        var out = [UInt64](repeating: 0, count: limbs.count + other.limbs.count)
        for i in 0 ..< limbs.count {
            var carry: UInt64 = 0
            for j in 0 ..< other.limbs.count {
                let (hi, lo) = limbs[i].multipliedFullWidth(by: other.limbs[j])
                let (s1, c1) = out[i + j].addingReportingOverflow(lo)
                let (s2, c2) = s1.addingReportingOverflow(carry)
                out[i + j] = s2
                carry = hi &+ (c1 ? 1 : 0) &+ (c2 ? 1 : 0)
            }
            out[i + other.limbs.count] &+= carry
        }
        return BigNat(limbs: out)
    }

    /// Computes the exact bit length of a non-empty `BigNat` from its limb count and top-limb leading zeros.
    ///
    /// @fc:proof realizes smt2:bigNatBitLength
    /// @fc:spec requires: limbCount >= 1
    /// @fc:spec requires: limbCount <= 1_000_000
    /// @fc:spec requires: leadingZeros >= 0
    /// @fc:spec requires: leadingZeros < 64
    /// @fc:spec ensures: result >= 1
    /// @fc:spec ensures: result <= limbCount * 64
    static func bigNatBitLength(limbCount: Int, leadingZeros: Int) -> Int {
        limbCount * 64 - leadingZeros
    }

    /// Quotient and remainder (`Nat.div` / `Nat.mod` semantics: dividing by `0` returns `(0, self)`).
    public func divMod(_ divisor: BigNat) -> (quotient: BigNat, remainder: BigNat) {
        if divisor.isZero { return (.zero, self) }
        if self < divisor { return (.zero, self) }
        if let a = uint64Value, let b = divisor.uint64Value {
            return (BigNat(a / b), BigNat(a % b))
        }
        let bitCount = Self.bigNatBitLength(
            limbCount: limbs.count,
            leadingZeros: limbs[limbs.count - 1].leadingZeroBitCount
        )
        var qLimbs = [UInt64](repeating: 0, count: limbs.count)
        var rem = BigNat.zero
        for bit in stride(from: bitCount - 1, through: 0, by: -1) {
            rem = rem.shl1(bit: (limbs[bit / 64] >> (bit % 64)) & 1)
            if rem >= divisor {
                rem = rem.sub(divisor)
                qLimbs[bit / 64] |= (1 << (bit % 64))
            }
        }
        return (BigNat(limbs: qLimbs), rem)
    }

    /// Decimal rendering (iterative repeated division by `10^19`).
    public var decimalDescription: String {
        if isZero { return "0" }
        if let v = uint64Value { return String(v) }
        let chunkBase: UInt64 = 10_000_000_000_000_000_000  // 10^19
        var cur = self
        var chunks: [UInt64] = []
        while !cur.isZero {
            let (q, r) = cur.divModSmall(chunkBase)
            chunks.append(r)
            cur = q
        }
        var out = String(chunks.removeLast())
        for chunk in chunks.reversed() {
            let s = String(chunk)
            if s.count < 19 { out.append(String(repeating: "0", count: 19 - s.count)) }
            out.append(s)
        }
        return out
    }

    private func mulAddSmall(_ factor: UInt64, add increment: UInt64) -> BigNat {
        var out: [UInt64] = []
        out.reserveCapacity(limbs.count + 1)
        var carry = increment
        for limb in limbs {
            let (hi, lo) = limb.multipliedFullWidth(by: factor)
            let (sum, ov) = lo.addingReportingOverflow(carry)
            out.append(sum)
            carry = hi &+ (ov ? 1 : 0)
        }
        if carry > 0 { out.append(carry) }
        return BigNat(limbs: out)
    }

    private func shl1(bit: UInt64) -> BigNat {
        var out: [UInt64] = []
        out.reserveCapacity(limbs.count + 1)
        var carry = bit
        for limb in limbs {
            out.append((limb << 1) | carry)
            carry = limb >> 63
        }
        if carry > 0 { out.append(carry) }
        return BigNat(limbs: out)
    }

    private func divModSmall(_ divisor: UInt64) -> (BigNat, UInt64) {
        var q = [UInt64](repeating: 0, count: limbs.count)
        var rem: UInt64 = 0
        for i in stride(from: limbs.count - 1, through: 0, by: -1) {
            let (quot, r) = divisor.dividingFullWidth((high: rem, low: limbs[i]))
            q[i] = quot
            rem = r
        }
        return (BigNat(limbs: q), rem)
    }
}
