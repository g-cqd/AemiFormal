internal import FormalSupport

extension SMTLibParser {
    static func checkBitWidth(_ width: Int, operation: String, budget: inout Budget) throws(SATError) {
        guard width > 0, width <= maxBitVecWidth else {
            throw .typeError("bit-vector width \(width) out of bounds")
        }
        do { try budget.checkNodes(width, operation: operation) } catch { throw .limit(error) }
    }

    static func decodeHexBits(_ hex: String, budget: inout Budget) throws(SATError) -> [Bool] {
        guard !hex.isEmpty else { throw .parseError("empty hex literal") }
        guard hex.utf8.count <= maxBitVecWidth / 4 else {
            throw .typeError("bit-vector width exceeds limit")
        }
        let width = hex.utf8.count * 4
        try checkBitWidth(width, operation: "SMTLibParser.decodeHexBits", budget: &budget)
        var msbBits: [Bool] = []
        msbBits.reserveCapacity(width)
        for b in hex.utf8 {
            let nibble: UInt8
            if b >= 0x30 && b <= 0x39 {
                nibble = b - 0x30
            } else if b >= 0x61 && b <= 0x66 {
                nibble = b - 0x61 + 10
            } else if b >= 0x41 && b <= 0x46 {
                nibble = b - 0x41 + 10
            } else {
                throw .parseError("invalid hex digit in `#x\(hex)`")
            }
            msbBits.append((nibble & 8) != 0)
            msbBits.append((nibble & 4) != 0)
            msbBits.append((nibble & 2) != 0)
            msbBits.append((nibble & 1) != 0)
        }
        return Array(msbBits.reversed())
    }

    static func decodeBinBits(_ bin: String, budget: inout Budget) throws(SATError) -> [Bool] {
        guard !bin.isEmpty else { throw .parseError("empty binary literal") }
        let width = bin.utf8.count
        try checkBitWidth(width, operation: "SMTLibParser.decodeBinBits", budget: &budget)
        var msbBits: [Bool] = []
        msbBits.reserveCapacity(width)
        for b in bin.utf8 {
            if b == 0x30 {
                msbBits.append(false)
            } else if b == 0x31 {
                msbBits.append(true)
            } else {
                throw .parseError("invalid binary digit in `#b\(bin)`")
            }
        }
        return Array(msbBits.reversed())
    }

    static func decodeDecimalBits(_ dec: String, width: Int, budget: inout Budget) throws(SATError) -> [Bool] {
        guard !dec.isEmpty, dec.utf8.allSatisfy({ $0 >= 0x30 && $0 <= 0x39 }) else {
            throw .parseError("invalid decimal bit-vector literal `bv\(dec)`")
        }
        try checkBitWidth(width, operation: "SMTLibParser.decodeDecimalBits", budget: &budget)
        if width <= 64, let u = UInt64(dec) {
            var bits: [Bool] = []
            bits.reserveCapacity(width)
            for i in 0 ..< width { bits.append(((u >> i) & 1) != 0) }
            return bits
        }
        var digits: [UInt8] = dec.utf8.map { $0 - 0x30 }
        var bits = [Bool](repeating: false, count: width)
        for bitIdx in 0 ..< width {
            do { try budget.consumeSteps(operation: "SMTLibParser.decodeDecimalBits") } catch { throw .limit(error) }
            var rem: UInt16 = 0
            var next: [UInt8] = []
            next.reserveCapacity(digits.count)
            for d in digits {
                let cur = rem * 10 + UInt16(d)
                let q = UInt8(cur >> 1)
                rem = cur & 1
                if !next.isEmpty || q != 0 { next.append(q) }
            }
            bits[bitIdx] = rem != 0
            digits = next
            if digits.isEmpty { break }
        }
        return bits
    }
}
