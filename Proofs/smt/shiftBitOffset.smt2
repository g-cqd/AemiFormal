; id: shiftBitOffset
; claim: formal contract and trap-freedom proof for BigNat.shiftBitOffset(_:)
; expect: sat unsat unsat unsat
(set-logic QF_BV)
(declare-const |bits| (_ BitVec 64))

; obligation: shiftBitOffset_non_vacuity (preconditions of `BigNat.shiftBitOffset(_:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |bits| (_ bv0 64)) (bvsle |bits| (_ bv1048576 64))))
(check-sat)
(pop)

; obligation: shiftBitOffset_trap-freedom_1 (checked `%` has non-zero divisor and no MIN / -1 overflow)
(push)
(assert (and (and (bvsge |bits| (_ bv0 64)) (bvsle |bits| (_ bv1048576 64))) (not (and (not (= (_ bv64 64) (_ bv0 64))) (not (and (= |bits| #x8000000000000000) (= (_ bv64 64) (bvneg (_ bv1 64)))))))))
(check-sat)
(pop)

; obligation: shiftBitOffset_ensures_1 (postcondition `result >= 0` holds on all exit paths)
(push)
(assert (and (and (bvsge |bits| (_ bv0 64)) (bvsle |bits| (_ bv1048576 64))) (not (bvsge (bvsrem |bits| (_ bv64 64)) (_ bv0 64)))))
(check-sat)
(pop)

; obligation: shiftBitOffset_ensures_2 (postcondition `result < 64` holds on all exit paths)
(push)
(assert (and (and (bvsge |bits| (_ bv0 64)) (bvsle |bits| (_ bv1048576 64))) (not (bvslt (bvsrem |bits| (_ bv64 64)) (_ bv64 64)))))
(check-sat)
(pop)
