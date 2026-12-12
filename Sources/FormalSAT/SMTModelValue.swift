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

    /// Formats this value as a standard SMT-LIB 2 literal (`true`/`false`/`#x...`/`#b...`).
    public var smtLiteral: String {
        switch self {
            case .bool(let b): return b ? "true" : "false"
            case .bv(let bits):
                if !bits.isEmpty && bits.count % 4 == 0 {
                    let hexDigits = Array("0123456789abcdef")
                    var chars: [Character] = ["#", "x"]
                    for nibble in stride(from: bits.count - 4, through: 0, by: -4) {
                        var v = 0
                        if bits[nibble] { v |= 1 }
                        if bits[nibble + 1] { v |= 2 }
                        if bits[nibble + 2] { v |= 4 }
                        if bits[nibble + 3] { v |= 8 }
                        chars.append(hexDigits[v])
                    }
                    return String(chars)
                }
                var chars: [Character] = ["#", "b"]
                for i in stride(from: bits.count - 1, through: 0, by: -1) {
                    chars.append(bits[i] ? "1" : "0")
                }
                return String(chars)
        }
    }
}
