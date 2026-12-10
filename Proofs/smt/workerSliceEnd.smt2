; id: workerSliceEnd
; claim: formal contract and trap-freedom proof for LeanChecker.workerSliceEnd(start:chunk:total:)
; expect: sat unsat unsat unsat
(set-logic QF_BV)
(declare-const |start| (_ BitVec 64))
(declare-const |chunk| (_ BitVec 64))
(declare-const |total| (_ BitVec 64))

; obligation: workerSliceEnd_non_vacuity (preconditions of `LeanChecker.workerSliceEnd(start:chunk:total:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |start| (_ bv0 64)) (bvsge |chunk| (_ bv1 64)) (bvsge |total| (_ bv0 64)) (bvsle |start| |total|) (bvsle |chunk| |total|) (bvsle |total| (_ bv1000000000 64))))
(check-sat)
(pop)

; obligation: workerSliceEnd_trap-freedom_1 (checked `+` does not overflow)
(push)
(assert (and (and (bvsge |start| (_ bv0 64)) (bvsge |chunk| (_ bv1 64)) (bvsge |total| (_ bv0 64)) (bvsle |start| |total|) (bvsle |chunk| |total|) (bvsle |total| (_ bv1000000000 64))) (not (= (bvadd ((_ sign_extend 1) |start|) ((_ sign_extend 1) |chunk|)) ((_ sign_extend 1) ((_ extract 63 0) (bvadd ((_ sign_extend 1) |start|) ((_ sign_extend 1) |chunk|))))))))
(check-sat)
(pop)

; obligation: workerSliceEnd_ensures_1 (postcondition `result >= start` holds on all exit paths)
(push)
(assert (and (and (bvsge |start| (_ bv0 64)) (bvsge |chunk| (_ bv1 64)) (bvsge |total| (_ bv0 64)) (bvsle |start| |total|) (bvsle |chunk| |total|) (bvsle |total| (_ bv1000000000 64))) (not (bvsge (ite (bvslt (bvadd |start| |chunk|) |total|) (bvadd |start| |chunk|) |total|) |start|))))
(check-sat)
(pop)

; obligation: workerSliceEnd_ensures_2 (postcondition `result <= total` holds on all exit paths)
(push)
(assert (and (and (bvsge |start| (_ bv0 64)) (bvsge |chunk| (_ bv1 64)) (bvsge |total| (_ bv0 64)) (bvsle |start| |total|) (bvsle |chunk| |total|) (bvsle |total| (_ bv1000000000 64))) (not (bvsle (ite (bvslt (bvadd |start| |chunk|) |total|) (bvadd |start| |chunk|) |total|) |total|))))
(check-sat)
(pop)
