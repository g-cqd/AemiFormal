public import FormalKernels
internal import Foundation

/// Disk-backed `WritableFileMap` open-addressed 128-bit fingerprint set for multi-billion-state
/// TLC exploration beyond physical RAM (Roadmap 0041 + 0012).
///
/// Layout per slot (24 bytes): `status` (1 B: 0=empty, 1=occupied) + 7 B padding + `lo` (8 B) + `hi` (8 B).
/// Backed by OS page cache via `MAP_SHARED` so working sets larger than RAM page smoothly to disk.
public final class DiskFingerprintSet {
    private static let slotStride = 24
    private var map: WritableFileMap
    public private(set) var capacity: Int
    public private(set) var count: Int
    public let path: String

    public init(path: String, initialCapacity: Int = 1024) throws(FormalStoreError) {
        let cap = Self.nextPowerOfTwo(max(64, initialCapacity))
        let byteLen = cap * Self.slotStride
        self.path = path
        self.capacity = cap
        self.count = 0
        self.map = try WritableFileMap(path: path, initialSize: byteLen)
        try zeroRange(from: 0, count: byteLen)
    }

    /// Inserts `fp` if absent; returns `true` iff `fp` was newly added.
    @discardableResult
    public func insert(_ fp: Fingerprint128) throws(FormalStoreError) -> Bool {
        if (count + 1) * 4 >= capacity * 3 {
            try grow()
        }
        return try insertUnchecked(fp)
    }

    /// Returns `true` iff `fp` is present in the disk-backed table.
    public func contains(_ fp: Fingerprint128) throws(FormalStoreError) -> Bool {
        let mask = capacity - 1
        var idx = Int(truncatingIfNeeded: fp.lo) & mask
        var step = 0
        while step < capacity {
            let entry = try map.read(at: idx * Self.slotStride, count: Self.slotStride)
            if entry[0] == 0 { return false }
            let lo = Self.readU64(entry, at: 8)
            let hi = Self.readU64(entry, at: 16)
            if lo == fp.lo && hi == fp.hi { return true }
            step += 1
            idx = (idx + step) & mask
        }
        return false
    }

    public func sync() throws(FormalStoreError) {
        try map.sync()
    }

    @discardableResult
    private func insertUnchecked(_ fp: Fingerprint128) throws(FormalStoreError) -> Bool {
        let mask = capacity - 1
        var idx = Int(truncatingIfNeeded: fp.lo) & mask
        var step = 0
        while step < capacity {
            let off = idx * Self.slotStride
            let entry = try map.read(at: off, count: Self.slotStride)
            if entry[0] == 0 {
                try map.write(Self.encodeSlot(fp), at: off)
                count += 1
                return true
            }
            let lo = Self.readU64(entry, at: 8)
            let hi = Self.readU64(entry, at: 16)
            if lo == fp.lo && hi == fp.hi { return false }
            step += 1
            idx = (idx + step) & mask
        }
        throw .ioError("DiskFingerprintSet table full")
    }

    private func grow() throws(FormalStoreError) {
        let oldCap = capacity
        var saved: [Fingerprint128] = []
        saved.reserveCapacity(count)
        for i in 0 ..< oldCap {
            let entry = try map.read(at: i * Self.slotStride, count: Self.slotStride)
            if entry[0] != 0 {
                saved.append(Fingerprint128(lo: Self.readU64(entry, at: 8), hi: Self.readU64(entry, at: 16)))
            }
        }
        let newCap = oldCap * 2
        let newBytes = newCap * Self.slotStride
        try map.grow(to: newBytes)
        try zeroRange(from: 0, count: newBytes)
        capacity = newCap
        count = 0
        for fp in saved {
            _ = try insertUnchecked(fp)
        }
    }

    private func zeroRange(from offset: Int, count: Int) throws(FormalStoreError) {
        let zeros = [UInt8](repeating: 0, count: min(65_536, count))
        var pos = offset
        let end = offset + count
        while pos < end {
            let n = min(zeros.count, end - pos)
            try map.write(n == zeros.count ? zeros : Array(zeros[0 ..< n]), at: pos)
            pos += n
        }
    }

    private static func encodeSlot(_ fp: Fingerprint128) -> [UInt8] {
        var b = [UInt8](repeating: 0, count: slotStride)
        b[0] = 1
        writeU64(fp.lo, into: &b, at: 8)
        writeU64(fp.hi, into: &b, at: 16)
        return b
    }

    private static func writeU64(_ v: UInt64, into b: inout [UInt8], at off: Int) {
        for i in 0 ..< 8 { b[off + i] = UInt8(truncatingIfNeeded: v >> (i * 8)) }
    }

    private static func readU64(_ b: [UInt8], at off: Int) -> UInt64 {
        var v: UInt64 = 0
        for i in 0 ..< 8 { v |= UInt64(b[off + i]) << (i * 8) }
        return v
    }

    private static func nextPowerOfTwo(_ n: Int) -> Int {
        var p = 64
        while p < n && p < (1 << 60) { p <<= 1 }
        return p
    }
}
