; id: secondWatchIndex
; claim: formal contract and trap-freedom proof for CDCLSolver.secondWatchIndex(litCount:)
; expect: sat unsat unsat
(set-logic QF_BV)
(declare-const |litCount| (_ BitVec 64))

; obligation: secondWatchIndex_non_vacuity (preconditions of `CDCLSolver.secondWatchIndex(litCount:)` are satisfiable (non-vacuous))
(push)
(assert (bvsge |litCount| (_ bv2 64)))
(check-sat)
(pop)

; obligation: secondWatchIndex_ensures_1 (postcondition `result == 1` holds on all exit paths)
(push)
(assert (and (bvsge |litCount| (_ bv2 64)) (not (= (_ bv1 64) (_ bv1 64)))))
(check-sat)
(pop)

; obligation: secondWatchIndex_ensures_2 (postcondition `result < litCount` holds on all exit paths)
(push)
(assert (and (bvsge |litCount| (_ bv2 64)) (not (bvslt (_ bv1 64) |litCount|))))
(check-sat)
(pop)
