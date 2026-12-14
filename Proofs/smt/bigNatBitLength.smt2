; id: bigNatBitLength
; claim: formal contract and trap-freedom proof for BigNat.bigNatBitLength(limbCount:leadingZeros:)
; expect: sat unsat unsat unsat unsat unsat
(set-logic QF_BV)
(declare-const |limbCount| (_ BitVec 64))
(declare-const |leadingZeros| (_ BitVec 64))

; obligation: bigNatBitLength_non_vacuity (preconditions of `BigNat.bigNatBitLength(limbCount:leadingZeros:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |limbCount| (_ bv1 64)) (bvsle |limbCount| (_ bv1000000 64)) (bvsge |leadingZeros| (_ bv0 64)) (bvslt |leadingZeros| (_ bv64 64))))
(check-sat)
(pop)

; obligation: bigNatBitLength_trap-freedom_1 (checked `*` does not overflow)
(push)
(assert (and (and (bvsge |limbCount| (_ bv1 64)) (bvsle |limbCount| (_ bv1000000 64)) (bvsge |leadingZeros| (_ bv0 64)) (bvslt |leadingZeros| (_ bv64 64))) (not (= (bvmul ((_ sign_extend 64) |limbCount|) ((_ sign_extend 64) (_ bv64 64))) ((_ sign_extend 64) ((_ extract 63 0) (bvmul ((_ sign_extend 64) |limbCount|) ((_ sign_extend 64) (_ bv64 64)))))))))
(check-sat)
(pop)

; obligation: bigNatBitLength_trap-freedom_2 (checked `-` does not overflow)
(push)
(assert (and (and (bvsge |limbCount| (_ bv1 64)) (bvsle |limbCount| (_ bv1000000 64)) (bvsge |leadingZeros| (_ bv0 64)) (bvslt |leadingZeros| (_ bv64 64))) (not (= (bvsub ((_ sign_extend 1) (bvmul |limbCount| (_ bv64 64))) ((_ sign_extend 1) |leadingZeros|)) ((_ sign_extend 1) ((_ extract 63 0) (bvsub ((_ sign_extend 1) (bvmul |limbCount| (_ bv64 64))) ((_ sign_extend 1) |leadingZeros|))))))))
(check-sat)
(pop)

; obligation: bigNatBitLength_ensures_1 (postcondition `result >= 1` holds on all exit paths)
(push)
(assert (and (and (bvsge |limbCount| (_ bv1 64)) (bvsle |limbCount| (_ bv1000000 64)) (bvsge |leadingZeros| (_ bv0 64)) (bvslt |leadingZeros| (_ bv64 64))) (not (bvsge (bvsub (bvmul |limbCount| (_ bv64 64)) |leadingZeros|) (_ bv1 64)))))
(check-sat)
(pop)

; obligation: bigNatBitLength_ensures_2 (postcondition `result <= limbCount * 64` holds on all exit paths)
(push)
(assert (and (and (bvsge |limbCount| (_ bv1 64)) (bvsle |limbCount| (_ bv1000000 64)) (bvsge |leadingZeros| (_ bv0 64)) (bvslt |leadingZeros| (_ bv64 64))) (not (bvsle (bvsub (bvmul |limbCount| (_ bv64 64)) |leadingZeros|) (bvmul |limbCount| (_ bv64 64))))))
(check-sat)
(pop)

; obligation: bigNatBitLength_trap-freedom_3 (checked `*` does not overflow)
(push)
(assert (and (and (bvsge |limbCount| (_ bv1 64)) (bvsle |limbCount| (_ bv1000000 64)) (bvsge |leadingZeros| (_ bv0 64)) (bvslt |leadingZeros| (_ bv64 64))) (not (= (bvmul ((_ sign_extend 64) |limbCount|) ((_ sign_extend 64) (_ bv64 64))) ((_ sign_extend 64) ((_ extract 63 0) (bvmul ((_ sign_extend 64) |limbCount|) ((_ sign_extend 64) (_ bv64 64)))))))))
(check-sat)
(pop)
