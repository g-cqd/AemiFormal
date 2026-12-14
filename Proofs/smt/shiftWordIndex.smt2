; id: shiftWordIndex
; claim: formal contract and trap-freedom proof for BigNat.shiftWordIndex(_:)
; expect: sat unsat unsat unsat unsat unsat
(set-logic QF_BV)
(declare-const |bits| (_ BitVec 64))

; obligation: shiftWordIndex_non_vacuity (preconditions of `BigNat.shiftWordIndex(_:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |bits| (_ bv0 64)) (bvsle |bits| (_ bv1048576 64))))
(check-sat)
(pop)

; obligation: shiftWordIndex_trap-freedom_1 (checked `/` has non-zero divisor and no MIN / -1 overflow)
(push)
(assert (and (and (bvsge |bits| (_ bv0 64)) (bvsle |bits| (_ bv1048576 64))) (not (and (not (= (_ bv64 64) (_ bv0 64))) (not (and (= |bits| #x8000000000000000) (= (_ bv64 64) (bvneg (_ bv1 64)))))))))
(check-sat)
(pop)

; obligation: shiftWordIndex_ensures_1 (postcondition `result >= 0` holds on all exit paths)
(push)
(assert (and (and (bvsge |bits| (_ bv0 64)) (bvsle |bits| (_ bv1048576 64))) (not (bvsge (bvsdiv |bits| (_ bv64 64)) (_ bv0 64)))))
(check-sat)
(pop)

; obligation: shiftWordIndex_ensures_2 (postcondition `result <= 16_384` holds on all exit paths)
(push)
(assert (and (and (bvsge |bits| (_ bv0 64)) (bvsle |bits| (_ bv1048576 64))) (not (bvsle (bvsdiv |bits| (_ bv64 64)) (_ bv16384 64)))))
(check-sat)
(pop)

; obligation: shiftWordIndex_ensures_3 (postcondition `result * 64 <= bits` holds on all exit paths)
(push)
(assert (and (and (bvsge |bits| (_ bv0 64)) (bvsle |bits| (_ bv1048576 64))) (not (bvsle (bvmul (bvsdiv |bits| (_ bv64 64)) (_ bv64 64)) |bits|))))
(check-sat)
(pop)

; obligation: shiftWordIndex_trap-freedom_2 (checked `*` does not overflow)
(push)
(assert (and (and (bvsge |bits| (_ bv0 64)) (bvsle |bits| (_ bv1048576 64))) (not (= (bvmul ((_ sign_extend 64) (bvsdiv |bits| (_ bv64 64))) ((_ sign_extend 64) (_ bv64 64))) ((_ sign_extend 64) ((_ extract 63 0) (bvmul ((_ sign_extend 64) (bvsdiv |bits| (_ bv64 64))) ((_ sign_extend 64) (_ bv64 64)))))))))
(check-sat)
(pop)
