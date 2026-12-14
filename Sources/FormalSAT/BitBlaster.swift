public import FormalSupport

/// Bit-vector bit-blaster over ``AIGBuilder`` encoding `QF_BV` operations into SAT clauses.
/// Bits are stored LSB-first (`bits[0]` = least significant bit, `bits[width - 1]` = sign bit).
public struct BitBlaster: Sendable {
    public var aig: AIGBuilder

    public init(recordProof: Bool = false) {
        self.aig = AIGBuilder(recordProof: recordProof)
    }

    public mutating func freshBV(width: Int, budget: inout Budget) throws(SATError) -> [SATLiteral] {
        guard width > 0, width <= SMTLibParser.maxBitVecWidth else { throw .typeError("bit-vector width invalid") }
        var bits: [SATLiteral] = []
        bits.reserveCapacity(width)
        for _ in 0 ..< width {
            bits.append(try aig.freshLiteral(budget: &budget))
        }
        return bits
    }

    public func constant(_ value: UInt64, width: Int) -> [SATLiteral] {
        var bits: [SATLiteral] = []
        bits.reserveCapacity(width)
        for i in 0 ..< width {
            let isOne = i < 64 && ((value >> UInt64(i)) & 1) != 0
            bits.append(isOne ? aig.trueLit : aig.falseLit)
        }
        return bits
    }

    public func constantBits(_ bitFlags: [Bool]) -> [SATLiteral] {
        bitFlags.map { $0 ? aig.trueLit : aig.falseLit }
    }

    public func asConstantUInt64(_ bits: [SATLiteral]) -> UInt64? {
        guard bits.count <= 64 else { return nil }
        var val: UInt64 = 0
        for (i, b) in bits.enumerated() {
            if b == aig.trueLit {
                val |= (1 as UInt64) << UInt64(i)
            } else if b != aig.falseLit {
                return nil
            }
        }
        return val
    }

    public func extract(_ bits: [SATLiteral], high: Int, low: Int) throws(SATError) -> [SATLiteral] {
        guard low >= 0, high >= low, high < bits.count else {
            throw .typeError("extract [\(high):\(low)] out of bounds for width \(bits.count)")
        }
        return Array(bits[low ... high])
    }

    public func zeroExtend(_ bits: [SATLiteral], by extra: Int) -> [SATLiteral] {
        bits + [SATLiteral](repeating: aig.falseLit, count: max(0, extra))
    }

    public func signExtend(_ bits: [SATLiteral], by extra: Int) -> [SATLiteral] {
        let sign = bits.last ?? aig.falseLit
        return bits + [SATLiteral](repeating: sign, count: max(0, extra))
    }

    public func concat(_ high: [SATLiteral], _ low: [SATLiteral]) -> [SATLiteral] {
        low + high
    }

    public func bvnot(_ a: [SATLiteral]) -> [SATLiteral] {
        a.map { aig.not($0) }
    }

    public mutating func bvand(_ a: [SATLiteral], _ b: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try checkSameWidth(a, b)
        var out: [SATLiteral] = []
        out.reserveCapacity(a.count)
        for i in 0 ..< a.count { out.append(try aig.and(a[i], b[i], budget: &budget)) }
        return out
    }

    public mutating func bvor(_ a: [SATLiteral], _ b: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try checkSameWidth(a, b)
        var out: [SATLiteral] = []
        out.reserveCapacity(a.count)
        for i in 0 ..< a.count { out.append(try aig.or(a[i], b[i], budget: &budget)) }
        return out
    }

    public mutating func bvxor(_ a: [SATLiteral], _ b: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try checkSameWidth(a, b)
        var out: [SATLiteral] = []
        out.reserveCapacity(a.count)
        for i in 0 ..< a.count { out.append(try aig.xor(a[i], b[i], budget: &budget)) }
        return out
    }

    public mutating func bvIte(
        _ cond: SATLiteral,
        _ thenBV: [SATLiteral],
        _ elseBV: [SATLiteral],
        budget: inout Budget
    ) throws(SATError) -> [SATLiteral] {
        try checkSameWidth(thenBV, elseBV)
        if cond == aig.trueLit { return thenBV }
        if cond == aig.falseLit { return elseBV }
        var out: [SATLiteral] = []
        out.reserveCapacity(thenBV.count)
        for i in 0 ..< thenBV.count {
            out.append(try aig.ite(cond, thenBV[i], elseBV[i], budget: &budget))
        }
        return out
    }

    public mutating func bvEq(_ a: [SATLiteral], _ b: [SATLiteral], budget: inout Budget) throws(SATError) -> SATLiteral
    {
        try checkSameWidth(a, b)
        var eqs: [SATLiteral] = []
        eqs.reserveCapacity(a.count)
        for i in 0 ..< a.count { eqs.append(try aig.iff(a[i], b[i], budget: &budget)) }
        return try aig.andAll(eqs, budget: &budget)
    }

    func checkSameWidth(_ a: [SATLiteral], _ b: [SATLiteral]) throws(SATError) {
        guard a.count == b.count else {
            throw .typeError("bit-vector width mismatch: \(a.count) vs \(b.count)")
        }
    }
}
