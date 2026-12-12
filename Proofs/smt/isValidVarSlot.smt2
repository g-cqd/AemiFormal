; id: isValidVarSlot
; claim: formal contract and trap-freedom proof for TLABytecodeProgram.isValidVarSlot(_:varCount:)
; expect: sat unsat unsat
(set-logic QF_BV)
(declare-const |slot| (_ BitVec 64))
(declare-const |varCount| (_ BitVec 64))

; obligation: isValidVarSlot_non_vacuity (preconditions of `TLABytecodeProgram.isValidVarSlot(_:varCount:)` are satisfiable (non-vacuous))
(push)
(assert (bvsge |varCount| (_ bv0 64)))
(check-sat)
(pop)

; obligation: isValidVarSlot_ensures_1 (postcondition `implies(result, slot >= 0 && slot < varCount)` holds on all exit paths)
(push)
(assert (and (bvsge |varCount| (_ bv0 64)) (not (=> (and (bvsge |slot| (_ bv0 64)) (bvslt |slot| |varCount|)) (and (bvsge |slot| (_ bv0 64)) (bvslt |slot| |varCount|))))))
(check-sat)
(pop)

; obligation: isValidVarSlot_ensures_2 (postcondition `implies(slot < 0 || slot >= varCount, !result)` holds on all exit paths)
(push)
(assert (and (bvsge |varCount| (_ bv0 64)) (not (=> (or (bvslt |slot| (_ bv0 64)) (bvsge |slot| |varCount|)) (not (and (bvsge |slot| (_ bv0 64)) (bvslt |slot| |varCount|)))))))
(check-sat)
(pop)
