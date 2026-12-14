; id: clampedBitWidth
; claim: formal contract and trap-freedom proof for SymbolicConfig.clampedBitWidth(_:)
; expect: sat unsat unsat
(set-logic QF_BV)
(declare-const |bits| (_ BitVec 64))

; obligation: clampedBitWidth_non_vacuity (preconditions of `SymbolicConfig.clampedBitWidth(_:)` are satisfiable (non-vacuous))
(push)
(assert true)
(check-sat)
(pop)

; obligation: clampedBitWidth_ensures_1 (postcondition `result >= 1` holds on all exit paths)
(push)
(assert (or (and (bvslt |bits| (_ bv1 64)) (not (bvsge (_ bv1 64) (_ bv1 64)))) (and (and (not (bvslt |bits| (_ bv1 64))) (bvsgt |bits| (_ bv64 64))) (not (bvsge (_ bv64 64) (_ bv1 64)))) (and (and (not (bvslt |bits| (_ bv1 64))) (not (bvsgt |bits| (_ bv64 64)))) (not (bvsge |bits| (_ bv1 64))))))
(check-sat)
(pop)

; obligation: clampedBitWidth_ensures_2 (postcondition `result <= 64` holds on all exit paths)
(push)
(assert (or (and (bvslt |bits| (_ bv1 64)) (not (bvsle (_ bv1 64) (_ bv64 64)))) (and (and (not (bvslt |bits| (_ bv1 64))) (bvsgt |bits| (_ bv64 64))) (not (bvsle (_ bv64 64) (_ bv64 64)))) (and (and (not (bvslt |bits| (_ bv1 64))) (not (bvsgt |bits| (_ bv64 64)))) (not (bvsle |bits| (_ bv64 64))))))
(check-sat)
(pop)
