/// Compact, cache-friendly open-addressed 128-bit fingerprint set for TLC state exploration
/// (Roadmap 0012 + 0037).
///
/// Stores `(lo, hi)` fingerprints in a contiguous flat array with power-of-two capacity and
/// linear probing (zero heap pointer chasing per state).
public struct FingerprintSet: Sendable {
    private struct Slot: Sendable {
        var occupied: Bool
        var lo: UInt64
        var hi: UInt64
    }

    private var slots: [Slot]
    public private(set) var count: Int

    public init(initialCapacity: Int = 64) {
        let cap = Self.nextPowerOfTwo(max(8, initialCapacity))
        self.slots = [Slot](repeating: Slot(occupied: false, lo: 0, hi: 0), count: cap)
        self.count = 0
    }

    public var capacity: Int { slots.count }

    /// Inserts `fp` if absent; returns `true` iff `fp` was newly inserted.
    @discardableResult
    public mutating func insert(_ fp: Fingerprint128) -> Bool {
        if (count + 1) * 10 >= slots.count * 7 {
            grow()
        }
        let cap = UInt64(slots.count)
        var index = Int(Fingerprint128.slotIndex(hashLo: fp.lo, capacity: cap))
        for _ in 0 ..< slots.count {
            let slot = slots[index]
            if !slot.occupied {
                slots[index] = Slot(occupied: true, lo: fp.lo, hi: fp.hi)
                count += 1
                return true
            }
            if slot.lo == fp.lo && slot.hi == fp.hi {
                return false
            }
            index = Int(Fingerprint128.nextProbeSlot(slot: UInt64(index), capacity: cap))
        }
        return false
    }

    /// Returns `true` iff `fp` is already recorded in the set.
    public func contains(_ fp: Fingerprint128) -> Bool {
        let cap = UInt64(slots.count)
        var index = Int(Fingerprint128.slotIndex(hashLo: fp.lo, capacity: cap))
        for _ in 0 ..< slots.count {
            let slot = slots[index]
            if !slot.occupied {
                return false
            }
            if slot.lo == fp.lo && slot.hi == fp.hi {
                return true
            }
            index = Int(Fingerprint128.nextProbeSlot(slot: UInt64(index), capacity: cap))
        }
        return false
    }

    private mutating func grow() {
        let newCap = slots.count * 2
        let oldSlots = slots
        slots = [Slot](repeating: Slot(occupied: false, lo: 0, hi: 0), count: newCap)
        count = 0
        for slot in oldSlots where slot.occupied {
            _ = insert(Fingerprint128(lo: slot.lo, hi: slot.hi))
        }
    }

    private static func nextPowerOfTwo(_ n: Int) -> Int {
        var power = 1
        while power < n && power < (1 << 62) {
            power <<= 1
        }
        return power
    }
}
