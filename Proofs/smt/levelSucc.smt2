; id: levelSucc
; claim: formal contract and trap-freedom proof for LeanLevel.levelSucc(_:)
; expect: sat unsat unsat unsat unsat
(set-logic QF_BV)
(declare-const |level| (_ BitVec 64))

; obligation: levelSucc_non_vacuity (preconditions of `LeanLevel.levelSucc(_:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |level| (_ bv0 64)) (bvslt |level| #x7fffffffffffffff)))
(check-sat)
(pop)

; obligation: levelSucc_trap-freedom_1 (checked `+` does not overflow)
(push)
(assert (and (and (bvsge |level| (_ bv0 64)) (bvslt |level| #x7fffffffffffffff)) (not (= (bvadd ((_ sign_extend 1) |level|) ((_ sign_extend 1) (_ bv1 64))) ((_ sign_extend 1) ((_ extract 63 0) (bvadd ((_ sign_extend 1) |level|) ((_ sign_extend 1) (_ bv1 64)))))))))
(check-sat)
(pop)

; obligation: levelSucc_ensures_1 (postcondition `result == level + 1` holds on all exit paths)
(push)
(assert (and (and (bvsge |level| (_ bv0 64)) (bvslt |level| #x7fffffffffffffff)) (not (= (bvadd |level| (_ bv1 64)) (bvadd |level| (_ bv1 64))))))
(check-sat)
(pop)

; obligation: levelSucc_ensures_2 (postcondition `result > level` holds on all exit paths)
(push)
(assert (and (and (bvsge |level| (_ bv0 64)) (bvslt |level| #x7fffffffffffffff)) (not (bvsgt (bvadd |level| (_ bv1 64)) |level|))))
(check-sat)
(pop)

; obligation: levelSucc_trap-freedom_2 (checked `+` does not overflow)
(push)
(assert (and (and (bvsge |level| (_ bv0 64)) (bvslt |level| #x7fffffffffffffff)) (not (= (bvadd ((_ sign_extend 1) |level|) ((_ sign_extend 1) (_ bv1 64))) ((_ sign_extend 1) ((_ extract 63 0) (bvadd ((_ sign_extend 1) |level|) ((_ sign_extend 1) (_ bv1 64)))))))))
(check-sat)
(pop)
