; id: isSafePowExponent
; claim: formal contract and trap-freedom proof for BigNat.isSafePowExponent(_:)
; expect: sat unsat
(set-logic QF_BV)
(declare-const |exp| (_ BitVec 64))

; obligation: isSafePowExponent_non_vacuity (preconditions of `BigNat.isSafePowExponent(_:)` are satisfiable (non-vacuous))
(push)
(assert true)
(check-sat)
(pop)

; obligation: isSafePowExponent_ensures_1 (postcondition `implies(result, exp <= 1_048_576)` holds on all exit paths)
(push)
(assert (and true (not (=> (bvule |exp| (_ bv1048576 64)) (bvule |exp| (_ bv1048576 64))))))
(check-sat)
(pop)
