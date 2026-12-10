; id: clampOffset
; claim: Profile v1 contract and trap-freedom proof for LineMap.clampOffset(_:count:)
; expect: sat unsat unsat
(set-logic QF_BV)
(declare-const |offset| (_ BitVec 64))
(declare-const |count| (_ BitVec 64))

; obligation: clampOffset_non_vacuity (preconditions of `LineMap.clampOffset(_:count:)` are satisfiable (non-vacuous))
(push)
(assert (bvsge |count| (_ bv0 64)))
(check-sat)
(pop)

; obligation: clampOffset_ensures_1 (postcondition `result >= 0` holds on all exit paths)
(push)
(assert (or (and (and (bvsge |count| (_ bv0 64)) (bvslt |offset| (_ bv0 64))) (not (bvsge (_ bv0 64) (_ bv0 64)))) (and (and (and (bvsge |count| (_ bv0 64)) (not (bvslt |offset| (_ bv0 64)))) (bvsgt |offset| |count|)) (not (bvsge |count| (_ bv0 64)))) (and (and (and (bvsge |count| (_ bv0 64)) (not (bvslt |offset| (_ bv0 64)))) (not (bvsgt |offset| |count|))) (not (bvsge |offset| (_ bv0 64))))))
(check-sat)
(pop)

; obligation: clampOffset_ensures_2 (postcondition `result <= count` holds on all exit paths)
(push)
(assert (or (and (and (bvsge |count| (_ bv0 64)) (bvslt |offset| (_ bv0 64))) (not (bvsle (_ bv0 64) |count|))) (and (and (and (bvsge |count| (_ bv0 64)) (not (bvslt |offset| (_ bv0 64)))) (bvsgt |offset| |count|)) (not (bvsle |count| |count|))) (and (and (and (bvsge |count| (_ bv0 64)) (not (bvslt |offset| (_ bv0 64)))) (not (bvsgt |offset| |count|))) (not (bvsle |offset| |count|)))))
(check-sat)
(pop)
