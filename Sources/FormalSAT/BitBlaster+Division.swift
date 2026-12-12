public import FormalSupport

extension BitBlaster {
    /// Unsigned division & remainder `(bvudiv(a, b), bvurem(a, b))` obeying SMT-LIB2 total semantics:
    /// `bvudiv(a, 0) = allOnes`, `bvurem(a, 0) = a`.
    ///
    /// Fast-paths constant power-of-two divisors to 0 gates, and uses a width-adaptive restoring
    /// binary divider for general divisors.
    public mutating func bvudivRem(
        _ a: [SATLiteral],
        _ b: [SATLiteral],
        budget: inout Budget
    ) throws(SATError) -> (quot: [SATLiteral], rem: [SATLiteral]) {
        try checkSameWidth(a, b)
        let w = a.count
        if let constB = asConstantUInt64(b) {
            if constB == 0 {
                return ([SATLiteral](repeating: aig.trueLit, count: w), a)
            }
            if (constB & (constB - 1)) == 0 {
                let k = constB.trailingZeroBitCount
                let quot = Array(a[k ..< w]) + [SATLiteral](repeating: aig.falseLit, count: k)
                let rem = Array(a[0 ..< k]) + [SATLiteral](repeating: aig.falseLit, count: w - k)
                return (quot, rem)
            }
        }

        // Precompute `upperAnyOne[k] = OR(b[k..<w])` so early restoring steps only compare `k` bits.
        var upperAnyOne = [SATLiteral](repeating: aig.falseLit, count: w + 1)
        for k in stride(from: w - 1, through: 0, by: -1) {
            upperAnyOne[k] = try aig.or(upperAnyOne[k + 1], b[k], budget: &budget)
        }
        let bIsZero = aig.not(upperAnyOne[0])

        // Skip leading constant-zero bits of dividend `a` (e.g. from interval narrowing):
        // dramatically shrinks 64-bit restoring division when active width < 64.
        var effA = w
        while effA > 0 && a[effA - 1] == aig.falseLit { effA -= 1 }

        var rem: [SATLiteral] = []
        var quot = [SATLiteral](repeating: aig.falseLit, count: w)

        for i in stride(from: effA - 1, through: 0, by: -1) {
            do { try budget.consumeSteps(operation: "BitBlaster.bvudivRem") } catch { throw .limit(error) }
            // Shift `a[i]` into LSB of `rem`, keeping width = min(w, rem.count + 1).
            var shifted = [a[i]]
            let keep = min(w - 1, rem.count)
            shifted.append(contentsOf: rem.prefix(keep))
            let k = shifted.count

            // `shifted >= b` iff upper bits of `b[k..<w]` are all 0 AND `shifted >= b[0..<k]`.
            let bSlice = Array(b[0 ..< k])
            let (diff, noBorrow) = try bvaddWithCarry(shifted, bvnot(bSlice), carryIn: aig.trueLit, budget: &budget)
            let canSub = try aig.and(aig.not(upperAnyOne[k]), noBorrow, budget: &budget)
            quot[i] = canSub
            rem = try bvIte(canSub, diff, shifted, budget: &budget)
        }

        // Enforce SMT-LIB2 division-by-zero semantics (`quot = ~0`, `rem = a`).
        let finalRem = rem.count < w ? zeroExtend(rem, by: w - rem.count) : rem
        let allOnes = [SATLiteral](repeating: aig.trueLit, count: w)
        let outQ = try bvIte(bIsZero, allOnes, quot, budget: &budget)
        let outR = try bvIte(bIsZero, a, finalRem, budget: &budget)
        return (outQ, outR)
    }

    public mutating func bvudiv(_ a: [SATLiteral], _ b: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try bvudivRem(a, b, budget: &budget).quot
    }

    public mutating func bvurem(_ a: [SATLiteral], _ b: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try bvudivRem(a, b, budget: &budget).rem
    }

    /// Signed division & remainder `(bvsdiv(s, t), bvsrem(s, t))` matching SMT-LIB2 semantics.
    public mutating func bvsdivRem(
        _ s: [SATLiteral],
        _ t: [SATLiteral],
        budget: inout Budget
    ) throws(SATError) -> (quot: [SATLiteral], rem: [SATLiteral]) {
        try checkSameWidth(s, t)
        let msbS = s[s.count - 1]
        let msbT = t[t.count - 1]
        if msbS == aig.falseLit && msbT == aig.falseLit {
            return try bvudivRem(s, t, budget: &budget)
        }
        let absS = try bvIte(msbS, try bvneg(s, budget: &budget), s, budget: &budget)
        let absT = try bvIte(msbT, try bvneg(t, budget: &budget), t, budget: &budget)
        let (uq, ur) = try bvudivRem(absS, absT, budget: &budget)
        let negQuot = try aig.xor(msbS, msbT, budget: &budget)
        let sq = try bvIte(negQuot, try bvneg(uq, budget: &budget), uq, budget: &budget)
        let sr = try bvIte(msbS, try bvneg(ur, budget: &budget), ur, budget: &budget)
        return (sq, sr)
    }

    public mutating func bvsdiv(_ s: [SATLiteral], _ t: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try bvsdivRem(s, t, budget: &budget).quot
    }

    public mutating func bvsrem(_ s: [SATLiteral], _ t: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try bvsdivRem(s, t, budget: &budget).rem
    }
}
