/// SwissTable-style SIMD open-addressed 128-bit fingerprint set for TLC state exploration
/// (Roadmap 0012 + 0037).
///
/// Stores 1-byte `h2` control tags in a flat array probed 16 lanes at a time via inline
/// `SIMD16<UInt8>` (NEON/SSE2/AVX2), with mirrored tail bytes and quadratic triangular group
/// probing at 75% max load factor for constant-time cache-friendly lookups up to 100M+ states.
/// @fc:proof realizes tla:FingerprintSet!Safe
public struct FingerprintSet: Sendable {
    private static let emptyTag: UInt8 = 0x00
    private static let groupWidth = 16
    private static let laneWeights = SIMD16<UInt8>(
        1,
        2,
        4,
        8,
        16,
        32,
        64,
        128,
        1,
        2,
        4,
        8,
        16,
        32,
        64,
        128
    )

    private var ctrl: [UInt8]
    private var slots: [Fingerprint128]
    public private(set) var count: Int

    public init(initialCapacity: Int = 64) {
        let cap = Self.nextPowerOfTwo(max(Self.groupWidth, initialCapacity))
        self.ctrl = [UInt8](repeating: Self.emptyTag, count: cap + Self.groupWidth)
        self.slots = [Fingerprint128](repeating: Fingerprint128(lo: 0, hi: 0), count: cap)
        self.count = 0
    }

    public var capacity: Int { slots.count }

    /// Computes a non-zero SwissTable `h2` control byte (`0x80 | (lowByte & 0x7F)`).
    /// @fc:proof realizes smt2:controlTag
    /// @fc:spec ensures: result >= 128
    /// @fc:spec ensures: result != 0
    @inline(__always)
    public static func controlTag(lowByte: UInt8) -> UInt8 {
        (lowByte & 0x7F) | 0x80
    }

    /// Inserts `fp` if absent; returns `true` iff `fp` was newly inserted.
    @discardableResult
    public mutating func insert(_ fp: Fingerprint128) -> Bool {
        // 75% max load factor keeps average probe length ~1.05 groups even at 100M entries.
        if (count &+ 1) &* 4 >= slots.count &* 3 {
            grow()
        }
        return insertUnchecked(fp)
    }

    /// Returns `true` iff `fp` is already recorded in the set.
    public func contains(_ fp: Fingerprint128) -> Bool {
        probe(fp).found
    }

    @inline(__always)
    private static func matchMask(_ group: SIMD16<UInt8>, tag: UInt8) -> UInt16 {
        let target = SIMD16<UInt8>(repeating: tag)
        let bits = SIMD16<UInt8>(repeating: 0).replacing(with: laneWeights, where: group .== target)
        let lo = UInt16(bits.lowHalf.wrappedSum())
        let hi = UInt16(bits.highHalf.wrappedSum())
        return lo | (hi &<< 8)
    }

    private func probe(_ fp: Fingerprint128) -> (found: Bool, emptySlot: Int) {
        let mask = slots.count &- 1
        let tag = Self.controlTag(lowByte: UInt8(truncatingIfNeeded: fp.hi))
        var groupStart = Int(truncatingIfNeeded: fp.lo) & mask
        var jump = 0

        return ctrl.withUnsafeBytes { ctrlRaw in
            slots.withUnsafeBufferPointer { slotBuf in
                guard let ctrlBase = ctrlRaw.baseAddress, let slotBase = slotBuf.baseAddress else {
                    return (false, 0)
                }
                while true {
                    // SAFETY: `groupStart <= mask` and `ctrl.count == slots.count + 16`, so 16 bytes are valid.
                    let group = unsafe ctrlBase.loadUnaligned(fromByteOffset: groupStart, as: SIMD16<UInt8>.self)
                    var matches = Self.matchMask(group, tag: tag)
                    while matches != 0 {
                        let lane = matches.trailingZeroBitCount
                        let idx = (groupStart &+ lane) & mask
                        // SAFETY: `idx <= mask < slots.count`.
                        if unsafe slotBase[idx] == fp {
                            return (true, idx)
                        }
                        matches &= matches &- 1
                    }
                    let empties = Self.matchMask(group, tag: Self.emptyTag)
                    if empties != 0 {
                        let lane = empties.trailingZeroBitCount
                        return (false, (groupStart &+ lane) & mask)
                    }
                    // Triangular probing visits every group mod 2^k without primary clustering.
                    jump &+= Self.groupWidth
                    groupStart = (groupStart &+ jump) & mask
                }
            }
        }
    }

    /// Inserts into the current table without triggering growth (breaks any call cycle with `grow()`).
    @discardableResult
    private mutating func insertUnchecked(_ fp: Fingerprint128) -> Bool {
        let outcome = probe(fp)
        if outcome.found { return false }
        let idx = outcome.emptySlot
        let tag = Self.controlTag(lowByte: UInt8(truncatingIfNeeded: fp.hi))
        ctrl[idx] = tag
        if idx < Self.groupWidth {
            ctrl[slots.count &+ idx] = tag
        }
        slots[idx] = fp
        count &+= 1
        return true
    }

    private mutating func grow() {
        let newCap = slots.count * 2
        let oldCtrl = ctrl
        let oldSlots = slots
        ctrl = [UInt8](repeating: Self.emptyTag, count: newCap + Self.groupWidth)
        slots = [Fingerprint128](repeating: Fingerprint128(lo: 0, hi: 0), count: newCap)
        count = 0
        for idx in 0 ..< oldSlots.count where oldCtrl[idx] != Self.emptyTag {
            insertUnchecked(oldSlots[idx])
        }
    }

    private static func nextPowerOfTwo(_ n: Int) -> Int {
        var power = Self.groupWidth
        while power < n && power < (1 << 62) {
            power <<= 1
        }
        return power
    }
}
