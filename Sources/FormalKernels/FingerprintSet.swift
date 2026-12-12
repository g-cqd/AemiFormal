/// SwissTable-style SIMD open-addressed 128-bit fingerprint set for TLC state exploration
/// (Roadmap 0012 + 0037).
///
/// Stores 1-byte `h2` control tags in a flat array probed 16 lanes at a time via NEON/AVX2
/// (`ByteScanner.matchControlGroup`), with mirrored tail bytes so every group load stays in-bounds.
/// @fc:proof realizes tla:FingerprintSet!Safe
public struct FingerprintSet: Sendable {
    private static let emptyTag: UInt8 = 0x00
    private static let groupWidth = 16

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
    public static func controlTag(lowByte: UInt8) -> UInt8 {
        (lowByte & 0x7F) | 0x80
    }

    /// Inserts `fp` if absent; returns `true` iff `fp` was newly inserted.
    @discardableResult
    public mutating func insert(_ fp: Fingerprint128) -> Bool {
        if (count + 1) * 8 >= slots.count * 7 {
            grow()
        }
        return insertUnchecked(fp)
    }

    /// Returns `true` iff `fp` is already recorded in the set.
    public func contains(_ fp: Fingerprint128) -> Bool {
        probe(fp).found
    }

    private func probe(_ fp: Fingerprint128) -> (found: Bool, emptySlot: Int) {
        let cap = UInt64(slots.count)
        let tag = Self.controlTag(lowByte: UInt8(truncatingIfNeeded: fp.hi))
        var groupStart = Int(Fingerprint128.slotIndex(hashLo: fp.lo, capacity: cap))
        let groups = max(1, slots.count / Self.groupWidth)

        for _ in 0 ..< groups {
            var matches = ByteScanner.matchControlGroup(in: ctrl, at: groupStart, tag: tag)
            while matches != 0 {
                let lane = matches.trailingZeroBitCount
                let idx = Int(Fingerprint128.slotIndex(hashLo: UInt64(groupStart + lane), capacity: cap))
                if slots[idx] == fp {
                    return (true, idx)
                }
                matches &= matches &- 1
            }
            let empties = ByteScanner.matchControlGroup(in: ctrl, at: groupStart, tag: Self.emptyTag)
            if empties != 0 {
                let lane = empties.trailingZeroBitCount
                let idx = Int(Fingerprint128.slotIndex(hashLo: UInt64(groupStart + lane), capacity: cap))
                return (false, idx)
            }
            groupStart = Int(Fingerprint128.slotIndex(hashLo: UInt64(groupStart + Self.groupWidth), capacity: cap))
        }
        return (false, 0)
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
            ctrl[slots.count + idx] = tag
        }
        slots[idx] = fp
        count += 1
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
