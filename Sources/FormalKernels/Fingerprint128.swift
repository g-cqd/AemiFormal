internal import CFormalKernels

/// A 128-bit state/term fingerprint produced bit-for-bit identically across NEON, AVX2, and scalar
/// backends (Roadmap 0037).
public struct Fingerprint128: Hashable, Sendable, CustomStringConvertible {
    public let lo: UInt64
    public let hi: UInt64

    public init(lo: UInt64, hi: UInt64) {
        self.lo = lo
        self.hi = hi
    }

    /// Computes the SIMD-accelerated or scalar 128-bit fingerprint of a borrowed `Span<UInt8>`.
    public static func hash(_ bytes: Span<UInt8>, seed: UInt64 = 0, mode: ByteScanner.ScanMode = .simd)
        -> Fingerprint128
    {
        hashSpan(bytes, seed: seed, mode: mode)
    }

    /// Computes the SIMD-accelerated or scalar 128-bit fingerprint of `bytes`.
    public static func hash(_ bytes: [UInt8], seed: UInt64 = 0, mode: ByteScanner.ScanMode = .simd) -> Fingerprint128 {
        // SAFETY: `buf` is valid for the closure; `buf.span` is `~Escapable`.
        bytes.withUnsafeBufferPointer { buf in
            hashSpan(unsafe buf.span, seed: seed, mode: mode)
        }
    }

    private static func hashSpan(_ bytes: Span<UInt8>, seed: UInt64, mode: ByteScanner.ScanMode) -> Fingerprint128 {
        let raw: af_hash128_t = bytes.withUnsafeBufferPointer { buf in
            // SAFETY: `buf.baseAddress` is valid for `buf.count` bytes; reads only `0..<buf.count`.
            mode == .scalar
                ? unsafe af_hash128_scalar(buf.baseAddress, buf.count, seed)
                : unsafe af_hash128(buf.baseAddress, buf.count, seed)
        }
        return Fingerprint128(lo: raw.lo, hi: raw.hi)
    }

    /// Computes the open-addressing table slot index for a power-of-two capacity (`mask = capacity - 1`).
    /// @fc:proof realizes smt2:slotIndex
    /// @fc:spec requires: capacity > 0
    /// @fc:spec requires: (capacity & (capacity - 1)) == 0
    /// @fc:spec ensures: result < capacity
    public static func slotIndex(hashLo: UInt64, capacity: UInt64) -> UInt64 {
        hashLo & (capacity &- 1)
    }

    /// Advances a linear-probe slot modulo a power-of-two capacity without overflow.
    /// @fc:proof realizes smt2:nextProbeSlot
    /// @fc:spec requires: capacity > 0
    /// @fc:spec requires: (capacity & (capacity - 1)) == 0
    /// @fc:spec requires: slot < capacity
    /// @fc:spec ensures: result < capacity
    public static func nextProbeSlot(slot: UInt64, capacity: UInt64) -> UInt64 {
        (slot &+ 1) & (capacity &- 1)
    }

    public var description: String {
        let hiHex = String(hi, radix: 16)
        let loHex = String(lo, radix: 16)
        let hiPad = String(repeating: "0", count: max(0, 16 - hiHex.count)) + hiHex
        let loPad = String(repeating: "0", count: max(0, 16 - loHex.count)) + loHex
        return hiPad + loPad
    }
}
