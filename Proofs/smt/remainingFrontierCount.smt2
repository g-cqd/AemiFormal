; id: remainingFrontierCount
; claim: formal contract and trap-freedom proof for TLCCheckpoint.remainingFrontierCount(head:totalNodes:)
; expect: sat unsat unsat unsat unsat unsat
(set-logic QF_BV)
(declare-const |head| (_ BitVec 64))
(declare-const |totalNodes| (_ BitVec 64))

; obligation: remainingFrontierCount_non_vacuity (preconditions of `TLCCheckpoint.remainingFrontierCount(head:totalNodes:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |head| (_ bv0 64)) (bvsge |totalNodes| |head|)))
(check-sat)
(pop)

; obligation: remainingFrontierCount_trap-freedom_1 (checked `-` does not overflow)
(push)
(assert (and (and (bvsge |head| (_ bv0 64)) (bvsge |totalNodes| |head|)) (not (= (bvsub ((_ sign_extend 1) |totalNodes|) ((_ sign_extend 1) |head|)) ((_ sign_extend 1) ((_ extract 63 0) (bvsub ((_ sign_extend 1) |totalNodes|) ((_ sign_extend 1) |head|))))))))
(check-sat)
(pop)

; obligation: remainingFrontierCount_ensures_1 (postcondition `result >= 0` holds on all exit paths)
(push)
(assert (and (and (bvsge |head| (_ bv0 64)) (bvsge |totalNodes| |head|)) (not (bvsge (bvsub |totalNodes| |head|) (_ bv0 64)))))
(check-sat)
(pop)

; obligation: remainingFrontierCount_ensures_2 (postcondition `result <= totalNodes` holds on all exit paths)
(push)
(assert (and (and (bvsge |head| (_ bv0 64)) (bvsge |totalNodes| |head|)) (not (bvsle (bvsub |totalNodes| |head|) |totalNodes|))))
(check-sat)
(pop)

; obligation: remainingFrontierCount_ensures_3 (postcondition `head + result == totalNodes` holds on all exit paths)
(push)
(assert (and (and (bvsge |head| (_ bv0 64)) (bvsge |totalNodes| |head|)) (not (= (bvadd |head| (bvsub |totalNodes| |head|)) |totalNodes|))))
(check-sat)
(pop)

; obligation: remainingFrontierCount_trap-freedom_2 (checked `+` does not overflow)
(push)
(assert (and (and (bvsge |head| (_ bv0 64)) (bvsge |totalNodes| |head|)) (not (= (bvadd ((_ sign_extend 1) |head|) ((_ sign_extend 1) (bvsub |totalNodes| |head|))) ((_ sign_extend 1) ((_ extract 63 0) (bvadd ((_ sign_extend 1) |head|) ((_ sign_extend 1) (bvsub |totalNodes| |head|)))))))))
(check-sat)
(pop)
