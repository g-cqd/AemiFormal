; id: unprovedCount
; claim: formal contract and trap-freedom proof for TLAPSReport.unprovedCount(total:proved:)
; expect: sat unsat unsat unsat unsat unsat
(set-logic QF_BV)
(declare-const |total| (_ BitVec 64))
(declare-const |proved| (_ BitVec 64))

; obligation: unprovedCount_non_vacuity (preconditions of `TLAPSReport.unprovedCount(total:proved:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |total| (_ bv0 64)) (bvsge |proved| (_ bv0 64)) (bvsle |proved| |total|)))
(check-sat)
(pop)

; obligation: unprovedCount_trap-freedom_1 (checked `-` does not overflow)
(push)
(assert (and (and (bvsge |total| (_ bv0 64)) (bvsge |proved| (_ bv0 64)) (bvsle |proved| |total|)) (not (= (bvsub ((_ sign_extend 1) |total|) ((_ sign_extend 1) |proved|)) ((_ sign_extend 1) ((_ extract 63 0) (bvsub ((_ sign_extend 1) |total|) ((_ sign_extend 1) |proved|))))))))
(check-sat)
(pop)

; obligation: unprovedCount_ensures_1 (postcondition `result >= 0` holds on all exit paths)
(push)
(assert (and (and (bvsge |total| (_ bv0 64)) (bvsge |proved| (_ bv0 64)) (bvsle |proved| |total|)) (not (bvsge (bvsub |total| |proved|) (_ bv0 64)))))
(check-sat)
(pop)

; obligation: unprovedCount_ensures_2 (postcondition `result <= total` holds on all exit paths)
(push)
(assert (and (and (bvsge |total| (_ bv0 64)) (bvsge |proved| (_ bv0 64)) (bvsle |proved| |total|)) (not (bvsle (bvsub |total| |proved|) |total|))))
(check-sat)
(pop)

; obligation: unprovedCount_ensures_3 (postcondition `proved + result == total` holds on all exit paths)
(push)
(assert (and (and (bvsge |total| (_ bv0 64)) (bvsge |proved| (_ bv0 64)) (bvsle |proved| |total|)) (not (= (bvadd |proved| (bvsub |total| |proved|)) |total|))))
(check-sat)
(pop)

; obligation: unprovedCount_trap-freedom_2 (checked `+` does not overflow)
(push)
(assert (and (and (bvsge |total| (_ bv0 64)) (bvsge |proved| (_ bv0 64)) (bvsle |proved| |total|)) (not (= (bvadd ((_ sign_extend 1) |proved|) ((_ sign_extend 1) (bvsub |total| |proved|))) ((_ sign_extend 1) ((_ extract 63 0) (bvadd ((_ sign_extend 1) |proved|) ((_ sign_extend 1) (bvsub |total| |proved|)))))))))
(check-sat)
(pop)
