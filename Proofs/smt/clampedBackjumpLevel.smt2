; id: clampedBackjumpLevel
; claim: formal contract and trap-freedom proof for CDCLSolver.clampedBackjumpLevel(candidate:decisionLevel:)
; expect: sat unsat unsat unsat
(set-logic QF_BV)
(declare-const |candidate| (_ BitVec 64))
(declare-const |decisionLevel| (_ BitVec 64))

; obligation: clampedBackjumpLevel_non_vacuity (preconditions of `CDCLSolver.clampedBackjumpLevel(candidate:decisionLevel:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |decisionLevel| (_ bv0 64)) (bvsge |candidate| (_ bv0 64))))
(check-sat)
(pop)

; obligation: clampedBackjumpLevel_ensures_1 (postcondition `result >= 0` holds on all exit paths)
(push)
(assert (and (and (bvsge |decisionLevel| (_ bv0 64)) (bvsge |candidate| (_ bv0 64))) (not (bvsge (ite (bvslt |candidate| |decisionLevel|) |candidate| |decisionLevel|) (_ bv0 64)))))
(check-sat)
(pop)

; obligation: clampedBackjumpLevel_ensures_2 (postcondition `result <= decisionLevel` holds on all exit paths)
(push)
(assert (and (and (bvsge |decisionLevel| (_ bv0 64)) (bvsge |candidate| (_ bv0 64))) (not (bvsle (ite (bvslt |candidate| |decisionLevel|) |candidate| |decisionLevel|) |decisionLevel|))))
(check-sat)
(pop)

; obligation: clampedBackjumpLevel_ensures_3 (postcondition `result <= candidate` holds on all exit paths)
(push)
(assert (and (and (bvsge |decisionLevel| (_ bv0 64)) (bvsge |candidate| (_ bv0 64))) (not (bvsle (ite (bvslt |candidate| |decisionLevel|) |candidate| |decisionLevel|) |candidate|))))
(check-sat)
(pop)
