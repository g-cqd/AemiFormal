; id: remainingBytes
; claim: formal contract and trap-freedom proof for PlusCalLexer.remainingBytes(offset:count:)
; expect: sat unsat unsat unsat unsat unsat
(set-logic QF_BV)
(declare-const |offset| (_ BitVec 64))
(declare-const |count| (_ BitVec 64))

; obligation: remainingBytes_non_vacuity (preconditions of `PlusCalLexer.remainingBytes(offset:count:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |offset| (_ bv0 64)) (bvsge |count| |offset|)))
(check-sat)
(pop)

; obligation: remainingBytes_trap-freedom_1 (checked `-` does not overflow)
(push)
(assert (and (and (bvsge |offset| (_ bv0 64)) (bvsge |count| |offset|)) (not (= (bvsub ((_ sign_extend 1) |count|) ((_ sign_extend 1) |offset|)) ((_ sign_extend 1) ((_ extract 63 0) (bvsub ((_ sign_extend 1) |count|) ((_ sign_extend 1) |offset|))))))))
(check-sat)
(pop)

; obligation: remainingBytes_ensures_1 (postcondition `result >= 0` holds on all exit paths)
(push)
(assert (and (and (bvsge |offset| (_ bv0 64)) (bvsge |count| |offset|)) (not (bvsge (bvsub |count| |offset|) (_ bv0 64)))))
(check-sat)
(pop)

; obligation: remainingBytes_ensures_2 (postcondition `result <= count` holds on all exit paths)
(push)
(assert (and (and (bvsge |offset| (_ bv0 64)) (bvsge |count| |offset|)) (not (bvsle (bvsub |count| |offset|) |count|))))
(check-sat)
(pop)

; obligation: remainingBytes_ensures_3 (postcondition `offset + result == count` holds on all exit paths)
(push)
(assert (and (and (bvsge |offset| (_ bv0 64)) (bvsge |count| |offset|)) (not (= (bvadd |offset| (bvsub |count| |offset|)) |count|))))
(check-sat)
(pop)

; obligation: remainingBytes_trap-freedom_2 (checked `+` does not overflow)
(push)
(assert (and (and (bvsge |offset| (_ bv0 64)) (bvsge |count| |offset|)) (not (= (bvadd ((_ sign_extend 1) |offset|) ((_ sign_extend 1) (bvsub |count| |offset|))) ((_ sign_extend 1) ((_ extract 63 0) (bvadd ((_ sign_extend 1) |offset|) ((_ sign_extend 1) (bvsub |count| |offset|)))))))))
(check-sat)
(pop)
