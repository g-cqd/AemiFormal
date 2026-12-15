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

        // Skip leading constant-zero bits of BOTH dividend `a` and divisor `b`!
        var effA = w
        while effA > 0 && a[effA - 1] == aig.falseLit { effA -= 1 }
        var effB = w
        while effB > 0 && b[effB - 1] == aig.falseLit { effB -= 1 }
        if effB == 0 {
            return ([SATLiteral](repeating: aig.trueLit, count: w), a)
        }
        // `upperAnyOne[k] = OR(b[k..<effB])` for `k < effB`, and `falseLit` for `k >= effB`.
        var upperAnyOne = [SATLiteral](repeating: aig.falseLit, count: w + 1)
        for k in stride(from: effB - 1, through: 0, by: -1) {
            upperAnyOne[k] = try aig.or(upperAnyOne[k + 1], b[k], budget: &budget)
        }
        let bIsZero = aig.not(upperAnyOne[0])

        var rem: [SATLiteral] = []
        var quot = [SATLiteral](repeating: aig.falseLit, count: w)

        for i in stride(from: effA - 1, through: 0, by: -1) {
            do { try budget.consumeSteps(operation: "BitBlaster.bvudivRem") } catch { throw .limit(error) }
            // Shift `a[i]` into LSB of `rem`. Since `b < 2^effB`, `rem` never needs more than `effB` bits
            // after subtraction, so `shifted` has width `k <= min(w, effB + 1)`!
            var shifted = [a[i]]
            let keep = min(w - 1, min(effB, rem.count))
            shifted.append(contentsOf: rem.prefix(keep))
            let k = shifted.count

            // `shifted >= b` iff upper bits `b[k..<effB]` are all 0 AND `shifted >= b[0..<k]`.
            let bSlice = Array(b[0 ..< k])
            let (diff, noBorrow) = try bvaddWithCarry(shifted, bvnot(bSlice), carryIn: aig.trueLit, budget: &budget)
            let canSub = try aig.and(aig.not(upperAnyOne[k]), noBorrow, budget: &budget)
            quot[i] = canSub
            rem = try bvIte(canSub, diff, shifted, budget: &budget)
            if rem.count > effB {
                // Top bit of `rem` is guaranteed 0 whenever `rem < b < 2^effB`; keep only `effB` bits
                // when `canSub` holds (note: if `!canSub`, `shifted < b < 2^effB` so top bit is ALSO 0!).
                rem.removeLast(rem.count - effB)
            }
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
        try bvsdivRemCore(s, t, needQuot: true, needRem: true, budget: &budget)
    }

    /// Exact sign-extension-aware absolute value `|x|` for two's-complement bit-vectors:
    /// if bits `k ..< w` are all identical to the sign bit `x[w - 1]`, then `x` lies in
    /// `[-2^k, 2^k - 1]`, so `|x|` fits in `k + 1` unsigned bits and bits `(k + 1) ..< w`
    /// are unconditionally `aig.falseLit` (`0`)!
    private mutating func signedAbs(_ x: [SATLiteral], budget: inout Budget) throws(SATError) -> [SATLiteral] {
        let w = x.count
        let msb = x[w - 1]
        if msb == aig.falseLit { return x }
        var k = w - 1
        while k > 0 && x[k - 1] == msb { k -= 1 }
        let lowWidth = k + 1
        let low = lowWidth == w ? x : Array(x[0 ..< lowWidth])
        let negLow = try bvneg(low, budget: &budget)
        let absLow = msb == aig.trueLit ? negLow : try bvIte(msb, negLow, low, budget: &budget)
        return lowWidth == w ? absLow : zeroExtend(absLow, by: w - lowWidth)
    }

    private mutating func conditionalNeg(
        _ x: [SATLiteral],
        if cond: SATLiteral,
        budget: inout Budget
    ) throws(SATError) -> [SATLiteral] {
        if cond == aig.falseLit { return x }
        let neg = try bvneg(x, budget: &budget)
        if cond == aig.trueLit { return neg }
        return try bvIte(cond, neg, x, budget: &budget)
    }

    private mutating func bvsdivRemCore(
        _ s: [SATLiteral],
        _ t: [SATLiteral],
        needQuot: Bool,
        needRem: Bool,
        budget: inout Budget
    ) throws(SATError) -> (quot: [SATLiteral], rem: [SATLiteral]) {
        try checkSameWidth(s, t)
        let msbS = s[s.count - 1]
        let msbT = t[t.count - 1]
        if msbS == aig.falseLit && msbT == aig.falseLit {
            return try bvudivRem(s, t, budget: &budget)
        }
        let absS = try signedAbs(s, budget: &budget)
        let absT = try signedAbs(t, budget: &budget)
        let (uq, ur) = try bvudivRem(absS, absT, budget: &budget)
        let sq: [SATLiteral]
        if needQuot {
            let negQuot = try aig.xor(msbS, msbT, budget: &budget)
            sq = try conditionalNeg(uq, if: negQuot, budget: &budget)
        } else {
            sq = uq
        }
        let sr = needRem ? try conditionalNeg(ur, if: msbS, budget: &budget) : ur
        return (sq, sr)
    }

    public mutating func bvsdiv(_ s: [SATLiteral], _ t: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try bvsdivRemCore(s, t, needQuot: true, needRem: false, budget: &budget).quot
    }

    public mutating func bvsrem(_ s: [SATLiteral], _ t: [SATLiteral], budget: inout Budget) throws(SATError)
        -> [SATLiteral]
    {
        try bvsdivRemCore(s, t, needQuot: false, needRem: true, budget: &budget).rem
    }
}
