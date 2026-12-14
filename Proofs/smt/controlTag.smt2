; id: controlTag
; claim: formal contract and trap-freedom proof for FingerprintSet.controlTag(lowByte:)
; expect: sat unsat unsat
(set-logic QF_BV)
(declare-const |lowByte| (_ BitVec 8))

; obligation: controlTag_non_vacuity (preconditions of `FingerprintSet.controlTag(lowByte:)` are satisfiable (non-vacuous))
(push)
(assert true)
(check-sat)
(pop)

; obligation: controlTag_ensures_1 (postcondition `result >= 128` holds on all exit paths)
(push)
(assert (and true (not (bvuge (bvor (bvand |lowByte| (_ bv127 8)) (_ bv128 8)) (_ bv128 8)))))
(check-sat)
(pop)

; obligation: controlTag_ensures_2 (postcondition `result != 0` holds on all exit paths)
(push)
(assert (and true (not (not (= (bvor (bvand |lowByte| (_ bv127 8)) (_ bv128 8)) (_ bv0 8))))))
(check-sat)
(pop)
