import LeanKernel
import Testing

@Suite("O4 Oracle: BigNat Algebraic & Bitwise Conformance")
struct BigNatOracleTests {
    private static func nextWord(_ state: inout UInt64) -> UInt64 {
        state = state &* 6_364_136_223_846_793_005 &+ 1_442_695_040_888_963_407
        return state ^ (state >> 29)
    }

    private static func randomBig(_ state: inout UInt64) -> BigNat {
        let limbs = Int(nextWord(&state) % 4) + 1
        var acc = BigNat(0)
        for _ in 0 ..< limbs {
            acc = (acc.shiftLeft(BigNat(64)) ?? BigNat(0)).add(BigNat(nextWord(&state)))
        }
        return acc
    }

    @Test("O4: 2,500 random multi-limb BigNat identities (div/mod, gcd, bitwise, shifts, add/sub/mul)")
    func bigNatAlgebraicAndBitwiseIdentities() {
        var rng: UInt64 = 0x0404_B16A_A700_0001
        for _ in 0 ..< 2_500 {
            let a = Self.randomBig(&rng)
            let b = Self.randomBig(&rng)
            let sum = a.add(b)
            #expect(sum == b.add(a))
            #expect(sum.sub(b) == a)
            #expect(sum.sub(a) == b)
            let prod = a.mul(b)
            #expect(prod == b.mul(a))
            if !b.isZero {
                let (q, r) = a.divMod(b)
                #expect(q.mul(b).add(r) == a)
                #expect(r < b)
                let (pq, pr) = prod.divMod(b)
                #expect(pq == a)
                #expect(pr.isZero)
            }
            if !a.isZero && !b.isZero {
                let g = a.gcd(b)
                #expect(!g.isZero)
                #expect(a.divMod(g).remainder.isZero)
                #expect(b.divMod(g).remainder.isZero)
            }
            #expect(a.land(b) == b.land(a))
            #expect(a.lor(b) == b.lor(a))
            #expect(a.xor(b).xor(b) == a)
            #expect(a.land(b).add(a.lor(b)) == sum)
            let sh = UInt64(Self.nextWord(&rng) % 130)
            if let shifted = a.shiftLeft(BigNat(sh)) {
                #expect(shifted.shiftRight(BigNat(sh)) == a)
            }
        }
    }
}
