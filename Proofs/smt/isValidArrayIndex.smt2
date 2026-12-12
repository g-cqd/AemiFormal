; id: isValidArrayIndex
; claim: formal contract and trap-freedom proof for LeanPrimitives.isValidArrayIndex(_:count:)
; expect: sat unsat unsat
(set-logic QF_BV)
(declare-const |index| (_ BitVec 64))
(declare-const |count| (_ BitVec 64))

; obligation: isValidArrayIndex_non_vacuity (preconditions of `LeanPrimitives.isValidArrayIndex(_:count:)` are satisfiable (non-vacuous))
(push)
(assert (bvsge |count| (_ bv0 64)))
(check-sat)
(pop)

; obligation: isValidArrayIndex_ensures_1 (postcondition `implies(result, index >= 0 && index < count)` holds on all exit paths)
(push)
(assert (and (bvsge |count| (_ bv0 64)) (not (=> (and (bvsge |index| (_ bv0 64)) (bvslt |index| |count|)) (and (bvsge |index| (_ bv0 64)) (bvslt |index| |count|))))))
(check-sat)
(pop)

; obligation: isValidArrayIndex_ensures_2 (postcondition `implies(index < 0 || index >= count, !result)` holds on all exit paths)
(push)
(assert (and (bvsge |count| (_ bv0 64)) (not (=> (or (bvslt |index| (_ bv0 64)) (bvsge |index| |count|)) (not (and (bvsge |index| (_ bv0 64)) (bvslt |index| |count|)))))))
(check-sat)
(pop)
