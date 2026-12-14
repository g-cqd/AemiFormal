; id: clampedTimeoutSeconds
; claim: formal contract and trap-freedom proof for OracleLimits.clampedTimeoutSeconds(_:)
; expect: sat unsat unsat
(set-logic QF_BV)
(declare-const |seconds| (_ BitVec 64))

; obligation: clampedTimeoutSeconds_non_vacuity (preconditions of `OracleLimits.clampedTimeoutSeconds(_:)` are satisfiable (non-vacuous))
(push)
(assert true)
(check-sat)
(pop)

; obligation: clampedTimeoutSeconds_ensures_1 (postcondition `result >= 1` holds on all exit paths)
(push)
(assert (or (and (bvslt |seconds| (_ bv1 64)) (not (bvsge (_ bv1 64) (_ bv1 64)))) (and (and (not (bvslt |seconds| (_ bv1 64))) (bvsgt |seconds| (_ bv3600 64))) (not (bvsge (_ bv3600 64) (_ bv1 64)))) (and (and (not (bvslt |seconds| (_ bv1 64))) (not (bvsgt |seconds| (_ bv3600 64)))) (not (bvsge |seconds| (_ bv1 64))))))
(check-sat)
(pop)

; obligation: clampedTimeoutSeconds_ensures_2 (postcondition `result <= 3600` holds on all exit paths)
(push)
(assert (or (and (bvslt |seconds| (_ bv1 64)) (not (bvsle (_ bv1 64) (_ bv3600 64)))) (and (and (not (bvslt |seconds| (_ bv1 64))) (bvsgt |seconds| (_ bv3600 64))) (not (bvsle (_ bv3600 64) (_ bv3600 64)))) (and (and (not (bvslt |seconds| (_ bv1 64))) (not (bvsgt |seconds| (_ bv3600 64)))) (not (bvsle |seconds| (_ bv3600 64))))))
(check-sat)
(pop)
