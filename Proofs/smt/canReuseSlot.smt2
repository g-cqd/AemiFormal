; id: canReuseSlot
; claim: formal contract and trap-freedom proof for LeanIRInterpreter.canReuseSlot(refCount:)
; expect: sat unsat unsat
(set-logic QF_BV)
(declare-const |refCount| (_ BitVec 64))

; obligation: canReuseSlot_non_vacuity (preconditions of `LeanIRInterpreter.canReuseSlot(refCount:)` are satisfiable (non-vacuous))
(push)
(assert (bvsge |refCount| (_ bv0 64)))
(check-sat)
(pop)

; obligation: canReuseSlot_ensures_1 (postcondition `implies(result, refCount == 1)` holds on all exit paths)
(push)
(assert (and (bvsge |refCount| (_ bv0 64)) (not (=> (= |refCount| (_ bv1 64)) (= |refCount| (_ bv1 64))))))
(check-sat)
(pop)

; obligation: canReuseSlot_ensures_2 (postcondition `implies(refCount != 1, !result)` holds on all exit paths)
(push)
(assert (and (bvsge |refCount| (_ bv0 64)) (not (=> (not (= |refCount| (_ bv1 64))) (not (= |refCount| (_ bv1 64)))))))
(check-sat)
(pop)
