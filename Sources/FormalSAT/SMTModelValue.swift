/// A concrete model value extracted from a satisfiable ``SMTSolver`` query.
public enum SMTModelValue: Hashable, Sendable {
    case bool(Bool)
    /// Bit-vector bits stored LSB-first (`bits.count == width`).
    case bv([Bool])

    /// Interprets a bit-vector model value as an unsigned 64-bit integer (truncating above 64 bits).
    public var unsignedInt64: UInt64? {
        guard case .bv(let bits) = self else { return nil }
        var acc: UInt64 = 0
        for i in 0 ..< min(bits.count, 64) where bits[i] {
            acc |= (UInt64(1) << UInt64(i))
        }
        return acc
    }

    /// Interprets a bit-vector model value as a two's-complement signed 64-bit integer.
    public var signedInt64: Int64? {
        guard case .bv(let bits) = self, !bits.isEmpty else { return nil }
        var acc: UInt64 = 0
        let limit = min(bits.count, 64)
        for i in 0 ..< limit where bits[i] {
            acc |= (UInt64(1) << UInt64(i))
        }
        if limit < 64 && bits[limit - 1] {
            let signMask = ~((UInt64(1) << UInt64(limit)) - 1)
            acc |= signMask
        }
        return Int64(bitPattern: acc)
    }
}
