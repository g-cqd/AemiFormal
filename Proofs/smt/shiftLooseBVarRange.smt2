; id: shiftLooseBVarRange
; claim: formal contract and trap-freedom proof for LeanEnvironment.shiftLooseBVarRange(_:)
; expect: sat unsat unsat unsat unsat unsat unsat unsat unsat
(set-logic QF_BV)
(declare-const |range| (_ BitVec 32))

; obligation: shiftLooseBVarRange_non_vacuity (preconditions of `LeanEnvironment.shiftLooseBVarRange(_:)` are satisfiable (non-vacuous))
(push)
(assert (bvule |range| (_ bv65535 32)))
(check-sat)
(pop)

; obligation: shiftLooseBVarRange_trap-freedom_1 (checked `-` does not overflow)
(push)
(assert (and (and (and (bvule |range| (_ bv65535 32)) (not (= |range| (_ bv0 32)))) (not (= |range| (_ bv65535 32)))) (not (= (bvsub ((_ zero_extend 1) |range|) ((_ zero_extend 1) (_ bv1 32))) ((_ zero_extend 1) ((_ extract 31 0) (bvsub ((_ zero_extend 1) |range|) ((_ zero_extend 1) (_ bv1 32)))))))))
(check-sat)
(pop)

; obligation: shiftLooseBVarRange_ensures_1 (postcondition `result <= 65535` holds on all exit paths)
(push)
(assert (or (and (and (bvule |range| (_ bv65535 32)) (= |range| (_ bv0 32))) (not (bvule (_ bv0 32) (_ bv65535 32)))) (and (and (and (bvule |range| (_ bv65535 32)) (not (= |range| (_ bv0 32)))) (= |range| (_ bv65535 32))) (not (bvule (_ bv65535 32) (_ bv65535 32)))) (and (and (and (bvule |range| (_ bv65535 32)) (not (= |range| (_ bv0 32)))) (not (= |range| (_ bv65535 32)))) (not (bvule (bvsub |range| (_ bv1 32)) (_ bv65535 32))))))
(check-sat)
(pop)

; obligation: shiftLooseBVarRange_ensures_2 (postcondition `implies(range == 0, result == 0)` holds on all exit paths)
(push)
(assert (or (and (and (bvule |range| (_ bv65535 32)) (= |range| (_ bv0 32))) (not (=> (= |range| (_ bv0 32)) (= (_ bv0 32) (_ bv0 32))))) (and (and (and (bvule |range| (_ bv65535 32)) (not (= |range| (_ bv0 32)))) (= |range| (_ bv65535 32))) (not (=> (= |range| (_ bv0 32)) (= (_ bv65535 32) (_ bv0 32))))) (and (and (and (bvule |range| (_ bv65535 32)) (not (= |range| (_ bv0 32)))) (not (= |range| (_ bv65535 32)))) (not (=> (= |range| (_ bv0 32)) (= (bvsub |range| (_ bv1 32)) (_ bv0 32)))))))
(check-sat)
(pop)

; obligation: shiftLooseBVarRange_ensures_3 (postcondition `implies(range == 65535, result == 65535)` holds on all exit paths)
(push)
(assert (or (and (and (bvule |range| (_ bv65535 32)) (= |range| (_ bv0 32))) (not (=> (= |range| (_ bv65535 32)) (= (_ bv0 32) (_ bv65535 32))))) (and (and (and (bvule |range| (_ bv65535 32)) (not (= |range| (_ bv0 32)))) (= |range| (_ bv65535 32))) (not (=> (= |range| (_ bv65535 32)) (= (_ bv65535 32) (_ bv65535 32))))) (and (and (and (bvule |range| (_ bv65535 32)) (not (= |range| (_ bv0 32)))) (not (= |range| (_ bv65535 32)))) (not (=> (= |range| (_ bv65535 32)) (= (bvsub |range| (_ bv1 32)) (_ bv65535 32)))))))
(check-sat)
(pop)

; obligation: shiftLooseBVarRange_ensures_4 (postcondition `implies(range > 0 && range < 65535, result == range - 1)` holds on all exit paths)
(push)
(assert (or (and (and (bvule |range| (_ bv65535 32)) (= |range| (_ bv0 32))) (not (=> (and (bvugt |range| (_ bv0 32)) (bvult |range| (_ bv65535 32))) (= (_ bv0 32) (bvsub |range| (_ bv1 32)))))) (and (and (and (bvule |range| (_ bv65535 32)) (not (= |range| (_ bv0 32)))) (= |range| (_ bv65535 32))) (not (=> (and (bvugt |range| (_ bv0 32)) (bvult |range| (_ bv65535 32))) (= (_ bv65535 32) (bvsub |range| (_ bv1 32)))))) (and (and (and (bvule |range| (_ bv65535 32)) (not (= |range| (_ bv0 32)))) (not (= |range| (_ bv65535 32)))) (not (=> (and (bvugt |range| (_ bv0 32)) (bvult |range| (_ bv65535 32))) (= (bvsub |range| (_ bv1 32)) (bvsub |range| (_ bv1 32))))))))
(check-sat)
(pop)

; obligation: shiftLooseBVarRange_trap-freedom_2 (checked `-` does not overflow)
(push)
(assert (and (and (and (bvule |range| (_ bv65535 32)) (= |range| (_ bv0 32))) (and (bvugt |range| (_ bv0 32)) (bvult |range| (_ bv65535 32)))) (not (= (bvsub ((_ zero_extend 1) |range|) ((_ zero_extend 1) (_ bv1 32))) ((_ zero_extend 1) ((_ extract 31 0) (bvsub ((_ zero_extend 1) |range|) ((_ zero_extend 1) (_ bv1 32)))))))))
(check-sat)
(pop)

; obligation: shiftLooseBVarRange_trap-freedom_3 (checked `-` does not overflow)
(push)
(assert (and (and (and (and (bvule |range| (_ bv65535 32)) (not (= |range| (_ bv0 32)))) (= |range| (_ bv65535 32))) (and (bvugt |range| (_ bv0 32)) (bvult |range| (_ bv65535 32)))) (not (= (bvsub ((_ zero_extend 1) |range|) ((_ zero_extend 1) (_ bv1 32))) ((_ zero_extend 1) ((_ extract 31 0) (bvsub ((_ zero_extend 1) |range|) ((_ zero_extend 1) (_ bv1 32)))))))))
(check-sat)
(pop)

; obligation: shiftLooseBVarRange_trap-freedom_4 (checked `-` does not overflow)
(push)
(assert (and (and (and (and (bvule |range| (_ bv65535 32)) (not (= |range| (_ bv0 32)))) (not (= |range| (_ bv65535 32)))) (and (bvugt |range| (_ bv0 32)) (bvult |range| (_ bv65535 32)))) (not (= (bvsub ((_ zero_extend 1) |range|) ((_ zero_extend 1) (_ bv1 32))) ((_ zero_extend 1) ((_ extract 31 0) (bvsub ((_ zero_extend 1) |range|) ((_ zero_extend 1) (_ bv1 32)))))))))
(check-sat)
(pop)
