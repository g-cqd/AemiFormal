; id: asciiDigitValue
; claim: formal contract and trap-freedom proof for LeanExportParser.asciiDigitValue(_:)
; expect: sat unsat unsat
(set-logic QF_BV)
(declare-const |byte| (_ BitVec 8))

; obligation: asciiDigitValue_non_vacuity (preconditions of `LeanExportParser.asciiDigitValue(_:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvuge |byte| (_ bv48 8)) (bvule |byte| (_ bv57 8))))
(check-sat)
(pop)

; obligation: asciiDigitValue_trap-freedom_1 (checked `-` does not overflow)
(push)
(assert (and (and (bvuge |byte| (_ bv48 8)) (bvule |byte| (_ bv57 8))) (not (= (bvsub ((_ zero_extend 1) |byte|) ((_ zero_extend 1) (_ bv48 8))) ((_ zero_extend 1) ((_ extract 7 0) (bvsub ((_ zero_extend 1) |byte|) ((_ zero_extend 1) (_ bv48 8)))))))))
(check-sat)
(pop)

; obligation: asciiDigitValue_ensures_1 (postcondition `result <= 9` holds on all exit paths)
(push)
(assert (and (and (bvuge |byte| (_ bv48 8)) (bvule |byte| (_ bv57 8))) (not (bvule (bvsub |byte| (_ bv48 8)) (_ bv9 8)))))
(check-sat)
(pop)
