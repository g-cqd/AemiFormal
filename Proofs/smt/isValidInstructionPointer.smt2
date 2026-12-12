; id: isValidInstructionPointer
; claim: formal contract and trap-freedom proof for TLABytecodeProgram.isValidInstructionPointer(_:codeCount:)
; expect: sat unsat unsat
(set-logic QF_BV)
(declare-const |ip| (_ BitVec 64))
(declare-const |codeCount| (_ BitVec 64))

; obligation: isValidInstructionPointer_non_vacuity (preconditions of `TLABytecodeProgram.isValidInstructionPointer(_:codeCount:)` are satisfiable (non-vacuous))
(push)
(assert (bvsge |codeCount| (_ bv0 64)))
(check-sat)
(pop)

; obligation: isValidInstructionPointer_ensures_1 (postcondition `implies(result, ip >= 0 && ip < codeCount)` holds on all exit paths)
(push)
(assert (and (bvsge |codeCount| (_ bv0 64)) (not (=> (and (bvsge |ip| (_ bv0 64)) (bvslt |ip| |codeCount|)) (and (bvsge |ip| (_ bv0 64)) (bvslt |ip| |codeCount|))))))
(check-sat)
(pop)

; obligation: isValidInstructionPointer_ensures_2 (postcondition `implies(ip < 0 || ip >= codeCount, !result)` holds on all exit paths)
(push)
(assert (and (bvsge |codeCount| (_ bv0 64)) (not (=> (or (bvslt |ip| (_ bv0 64)) (bvsge |ip| |codeCount|)) (not (and (bvsge |ip| (_ bv0 64)) (bvslt |ip| |codeCount|)))))))
(check-sat)
(pop)
