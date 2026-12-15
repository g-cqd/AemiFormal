public import FormalSupport

extension BitBlaster {
    /// Ripple-carry addition returning `(sum, carryOut)`.
    public mutating func bvaddWithCarry(
        _ a: [SATLiteral],
        _ b: [SATLiteral],
        carryIn: SATLiteral,
        budget: inout Budget
    ) throws(SATError) -> (sum: [SATLiteral], carryOut: SATLiteral) {
        try checkSameWidth(a, b)
        var sum: [SATLiteral] = []
        sum.reserveCapacity(a.count)
        var carry = carryIn
        for i in 0 ..< a.count {
            let axorb = try aig.xor(a[i], b[i], budget: &budget)
            sum.append(try aig.xor(axorb, carry, budget: &budget))
            let ab = try aig.and(a[i], b[i], budget: &budget)
            let cAxorb = try aig.and(carry, axorb, budget: &budget)
            carry = try aig.or(ab, cAxorb, budget: &budget)
        }
        return (sum, carry)
    }

    public mutating func bvadd(_ a: [SATLiteral], _ b: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try bvaddWithCarry(a, b, carryIn: aig.falseLit, budget: &budget).sum
    }

    public mutating func bvsub(_ a: [SATLiteral], _ b: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try bvaddWithCarry(a, bvnot(b), carryIn: aig.trueLit, budget: &budget).sum
    }

    public mutating func bvneg(_ a: [SATLiteral], budget: inout Budget) throws(SATError) -> [SATLiteral] {
        let zero = [SATLiteral](repeating: aig.falseLit, count: a.count)
        return try bvsub(zero, a, budget: &budget)
    }

    /// Unsigned less-than `a < b` (exact borrow out of `a - b`, trimming equal upper MSBs).
    public mutating func bvult(_ a: [SATLiteral], _ b: [SATLiteral], budget: inout Budget) throws(SATError)
        -> SATLiteral
    {
        try checkSameWidth(a, b)
        var eff = a.count
        while eff > 0 && a[eff - 1] == b[eff - 1] { eff -= 1 }
        if eff == 0 { return aig.falseLit }
        let aSlice = eff == a.count ? a : Array(a[0 ..< eff])
        let bSlice = eff == b.count ? b : Array(b[0 ..< eff])
        // a < b iff carryOut(a + ~b + 1) == false
        let (_, carryOut) = try bvaddWithCarry(aSlice, bvnot(bSlice), carryIn: aig.trueLit, budget: &budget)
        return aig.not(carryOut)
    }

    public mutating func bvule(_ a: [SATLiteral], _ b: [SATLiteral], budget: inout Budget) throws(SATError)
        -> SATLiteral
    {
        aig.not(try bvult(b, a, budget: &budget))
    }

    /// Signed less-than `a <s b`: flip sign bits and compare unsigned!
    public mutating func bvslt(_ a: [SATLiteral], _ b: [SATLiteral], budget: inout Budget) throws(SATError)
        -> SATLiteral
    {
        try checkSameWidth(a, b)
        var fa = a
        var fb = b
        fa[fa.count - 1] = aig.not(fa[fa.count - 1])
        fb[fb.count - 1] = aig.not(fb[fb.count - 1])
        return try bvult(fa, fb, budget: &budget)
    }

    public mutating func bvsle(_ a: [SATLiteral], _ b: [SATLiteral], budget: inout Budget) throws(SATError)
        -> SATLiteral
    {
        aig.not(try bvslt(b, a, budget: &budget))
    }

    /// Multiplication with constant-bit skipping on BOTH operands (shorter active operand drives loop!).
    public mutating func bvmul(_ a: [SATLiteral], _ b: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try checkSameWidth(a, b)
        let w = a.count
        var effA = w
        while effA > 0 && a[effA - 1] == aig.falseLit { effA -= 1 }
        var effB = w
        while effB > 0 && b[effB - 1] == aig.falseLit { effB -= 1 }
        if effA == 0 || effB == 0 {
            return [SATLiteral](repeating: aig.falseLit, count: w)
        }
        // Put the operand with fewer non-zero bits on the outer loop!
        var nzA = 0
        for i in 0 ..< effA where a[i] != aig.falseLit { nzA += 1 }
        var nzB = 0
        for i in 0 ..< effB where b[i] != aig.falseLit { nzB += 1 }
        let (x, y, effX, effY) = nzA < nzB ? (b, a, effB, effA) : (a, b, effA, effB)
        var acc = [SATLiteral](repeating: aig.falseLit, count: w)
        for i in 0 ..< effY {
            if y[i] == aig.falseLit { continue }
            let hi = min(w, i + effX)
            var partial = [SATLiteral](repeating: aig.falseLit, count: w)
            for j in 0 ..< (hi - i) {
                partial[i + j] = try aig.and(x[j], y[i], budget: &budget)
            }
            acc = try bvadd(acc, partial, budget: &budget)
        }
        return acc
    }

    public mutating func bvshl(_ a: [SATLiteral], _ shift: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try barrelShift(a, by: shift, kind: .left, budget: &budget)
    }

    public mutating func bvlshr(_ a: [SATLiteral], _ shift: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try barrelShift(a, by: shift, kind: .logicalRight, budget: &budget)
    }

    public mutating func bvashr(_ a: [SATLiteral], _ shift: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try barrelShift(a, by: shift, kind: .arithRight, budget: &budget)
    }

    private enum ShiftKind {
        case left
        case logicalRight
        case arithRight
    }

    private mutating func barrelShift(
        _ a: [SATLiteral],
        by shift: [SATLiteral],
        kind: ShiftKind,
        budget: inout Budget
    ) throws(SATError) -> [SATLiteral] {
        try checkSameWidth(a, shift)
        let w = a.count
        let fill: SATLiteral = (kind == .arithRight) ? (a.last ?? aig.falseLit) : aig.falseLit
        if let constShift = asConstantUInt64(shift) {
            return constantShift(a, amount: constShift, fill: fill, isLeft: kind == .left)
        }
        // Any shift >= w produces all-fill bits.
        var cur = a
        var step = 1
        var stage = 0
        while step < w && stage < shift.count {
            let shifted = constantShift(cur, amount: UInt64(step), fill: fill, isLeft: kind == .left)
            cur = try bvIte(shift[stage], shifted, cur, budget: &budget)
            step <<= 1
            stage += 1
        }
        let ovf = try aig.orAll(Array(shift[stage ..< w]), budget: &budget)
        let allFill = [SATLiteral](repeating: fill, count: w)
        return try bvIte(ovf, allFill, cur, budget: &budget)
    }

    private func constantShift(_ a: [SATLiteral], amount: UInt64, fill: SATLiteral, isLeft: Bool) -> [SATLiteral] {
        let w = a.count
        if amount >= UInt64(w) { return [SATLiteral](repeating: fill, count: w) }
        let k = Int(amount)
        if k == 0 { return a }
        guard isLeft else {
            return Array(a[k ..< w]) + [SATLiteral](repeating: fill, count: k)
        }
        return [SATLiteral](repeating: fill, count: k) + Array(a[0 ..< (w - k)])
    }
}
