extension BigNat {
    /// Maximum shift supported for `Nat.shiftLeft` kernel reduction to prevent memory exhaustion.
    private static let maxKernelShiftBits: UInt64 = 1 << 20

    /// Checks whether a `Nat.pow` exponent is within the kernel safety cap (`0...1_048_576`).
    ///
    /// @fc:proof realizes smt2:isSafePowExponent
    /// @fc:spec ensures: implies(result, exp <= 1_048_576)
    static func isSafePowExponent(_ exp: UInt64) -> Bool {
        exp <= 1_048_576
    }

    /// Computes the 64-bit limb word index for a bounded bit shift (`bits / 64`).
    ///
    /// @fc:proof realizes smt2:shiftWordIndex
    /// @fc:spec requires: bits >= 0
    /// @fc:spec requires: bits <= 1_048_576
    /// @fc:spec ensures: result >= 0
    /// @fc:spec ensures: result <= 16_384
    /// @fc:spec ensures: result * 64 <= bits
    static func shiftWordIndex(_ bits: Int) -> Int {
        bits / 64
    }

    /// Computes the intra-limb bit offset for a bounded bit shift (`bits % 64`).
    ///
    /// @fc:proof realizes smt2:shiftBitOffset
    /// @fc:spec requires: bits >= 0
    /// @fc:spec requires: bits <= 1_048_576
    /// @fc:spec ensures: result >= 0
    /// @fc:spec ensures: result < 64
    static func shiftBitOffset(_ bits: Int) -> Int {
        bits % 64
    }

    /// Exponentiation (`Nat.pow`), returning `nil` if the exponent exceeds the kernel safety cap.
    public func pow(_ exponent: BigNat) -> BigNat? {
        if exponent.isZero { return .one }
        if isZero { return .zero }
        if self == .one { return .one }
        guard let exp = exponent.uint64Value, Self.isSafePowExponent(exp) else { return nil }
        var base = self
        var e = exp
        var acc = BigNat.one
        while e > 0 {
            if (e & 1) == 1 { acc = acc.mul(base) }
            e >>= 1
            if e > 0 {
                if base.limbs.count > 16_384 { return nil }
                base = base.mul(base)
            }
        }
        return acc
    }

    /// Greatest common divisor (`Nat.gcd`), iterative Euclidean algorithm.
    public func gcd(_ other: BigNat) -> BigNat {
        var a = self
        var b = other
        while !b.isZero {
            let (_, r) = a.divMod(b)
            a = b
            b = r
        }
        return a
    }

    /// Bitwise AND (`Nat.land`).
    public func land(_ other: BigNat) -> BigNat {
        let count = min(limbs.count, other.limbs.count)
        guard count > 0 else { return .zero }
        var out: [UInt64] = []
        out.reserveCapacity(count)
        for i in 0 ..< count { out.append(limbs[i] & other.limbs[i]) }
        return BigNat(rawLimbs: out)
    }

    /// Bitwise OR (`Nat.lor`).
    public func lor(_ other: BigNat) -> BigNat {
        let count = max(limbs.count, other.limbs.count)
        guard count > 0 else { return .zero }
        var out: [UInt64] = []
        out.reserveCapacity(count)
        for i in 0 ..< count {
            let a: UInt64 = i < limbs.count ? limbs[i] : 0
            let b: UInt64 = i < other.limbs.count ? other.limbs[i] : 0
            out.append(a | b)
        }
        return BigNat(rawLimbs: out)
    }

    /// Bitwise XOR (`Nat.xor`).
    public func xor(_ other: BigNat) -> BigNat {
        let count = max(limbs.count, other.limbs.count)
        guard count > 0 else { return .zero }
        var out: [UInt64] = []
        out.reserveCapacity(count)
        for i in 0 ..< count {
            let a: UInt64 = i < limbs.count ? limbs[i] : 0
            let b: UInt64 = i < other.limbs.count ? other.limbs[i] : 0
            out.append(a ^ b)
        }
        return BigNat(rawLimbs: out)
    }

    /// Logical left shift (`Nat.shiftLeft`), returning `nil` if shift exceeds safety cap.
    public func shiftLeft(_ shift: BigNat) -> BigNat? {
        if isZero || shift.isZero { return self }
        guard let bits = shift.uint64Value, bits <= Self.maxKernelShiftBits else { return nil }
        let bitsInt = Int(bits)
        let wordShift = Self.shiftWordIndex(bitsInt)
        let bitShift = Self.shiftBitOffset(bitsInt)
        var out = [UInt64](repeating: 0, count: wordShift + limbs.count + (bitShift > 0 ? 1 : 0))
        if bitShift == 0 {
            for i in 0 ..< limbs.count { out[wordShift + i] = limbs[i] }
        } else {
            var carry: UInt64 = 0
            for i in 0 ..< limbs.count {
                let v = limbs[i]
                out[wordShift + i] = (v << bitShift) | carry
                carry = v >> (64 - bitShift)
            }
            if carry > 0 { out[wordShift + limbs.count] = carry }
        }
        return BigNat(rawLimbs: out)
    }

    /// Logical right shift (`Nat.shiftRight`).
    public func shiftRight(_ shift: BigNat) -> BigNat {
        if isZero || shift.isZero { return self }
        guard let bits = shift.uint64Value else { return .zero }
        let wordShift = Int(bits / 64)
        if wordShift >= limbs.count { return .zero }
        let bitShift = Int(bits % 64)
        let newCount = limbs.count - wordShift
        var out = [UInt64](repeating: 0, count: newCount)
        if bitShift == 0 {
            for i in 0 ..< newCount { out[i] = limbs[wordShift + i] }
        } else {
            for i in 0 ..< newCount {
                let lo = limbs[wordShift + i] >> bitShift
                let hi: UInt64 = (wordShift + i + 1 < limbs.count) ? (limbs[wordShift + i + 1] << (64 - bitShift)) : 0
                out[i] = lo | hi
            }
        }
        return BigNat(rawLimbs: out)
    }
}
