; id: deltaUnfoldSide
; claim: formal contract and trap-freedom proof for LeanChecker.deltaUnfoldSide(lhsHeight:rhsHeight:)
; expect: sat unsat unsat unsat unsat unsat
(set-logic QF_BV)
(declare-const |lhsHeight| (_ BitVec 32))
(declare-const |rhsHeight| (_ BitVec 32))

; obligation: deltaUnfoldSide_non_vacuity (preconditions of `LeanChecker.deltaUnfoldSide(lhsHeight:rhsHeight:)` are satisfiable (non-vacuous))
(push)
(assert true)
(check-sat)
(pop)

; obligation: deltaUnfoldSide_ensures_1 (postcondition `result >= 0` holds on all exit paths)
(push)
(assert (or (and (bvsgt |lhsHeight| |rhsHeight|) (not (bvsge (_ bv1 64) (_ bv0 64)))) (and (and (not (bvsgt |lhsHeight| |rhsHeight|)) (bvsgt |rhsHeight| |lhsHeight|)) (not (bvsge (_ bv2 64) (_ bv0 64)))) (and (and (not (bvsgt |lhsHeight| |rhsHeight|)) (not (bvsgt |rhsHeight| |lhsHeight|))) (not (bvsge (_ bv0 64) (_ bv0 64))))))
(check-sat)
(pop)

; obligation: deltaUnfoldSide_ensures_2 (postcondition `result <= 2` holds on all exit paths)
(push)
(assert (or (and (bvsgt |lhsHeight| |rhsHeight|) (not (bvsle (_ bv1 64) (_ bv2 64)))) (and (and (not (bvsgt |lhsHeight| |rhsHeight|)) (bvsgt |rhsHeight| |lhsHeight|)) (not (bvsle (_ bv2 64) (_ bv2 64)))) (and (and (not (bvsgt |lhsHeight| |rhsHeight|)) (not (bvsgt |rhsHeight| |lhsHeight|))) (not (bvsle (_ bv0 64) (_ bv2 64))))))
(check-sat)
(pop)

; obligation: deltaUnfoldSide_ensures_3 (postcondition `implies(lhsHeight > rhsHeight, result == 1)` holds on all exit paths)
(push)
(assert (or (and (bvsgt |lhsHeight| |rhsHeight|) (not (=> (bvsgt |lhsHeight| |rhsHeight|) (= (_ bv1 64) (_ bv1 64))))) (and (and (not (bvsgt |lhsHeight| |rhsHeight|)) (bvsgt |rhsHeight| |lhsHeight|)) (not (=> (bvsgt |lhsHeight| |rhsHeight|) (= (_ bv2 64) (_ bv1 64))))) (and (and (not (bvsgt |lhsHeight| |rhsHeight|)) (not (bvsgt |rhsHeight| |lhsHeight|))) (not (=> (bvsgt |lhsHeight| |rhsHeight|) (= (_ bv0 64) (_ bv1 64)))))))
(check-sat)
(pop)

; obligation: deltaUnfoldSide_ensures_4 (postcondition `implies(rhsHeight > lhsHeight, result == 2)` holds on all exit paths)
(push)
(assert (or (and (bvsgt |lhsHeight| |rhsHeight|) (not (=> (bvsgt |rhsHeight| |lhsHeight|) (= (_ bv1 64) (_ bv2 64))))) (and (and (not (bvsgt |lhsHeight| |rhsHeight|)) (bvsgt |rhsHeight| |lhsHeight|)) (not (=> (bvsgt |rhsHeight| |lhsHeight|) (= (_ bv2 64) (_ bv2 64))))) (and (and (not (bvsgt |lhsHeight| |rhsHeight|)) (not (bvsgt |rhsHeight| |lhsHeight|))) (not (=> (bvsgt |rhsHeight| |lhsHeight|) (= (_ bv0 64) (_ bv2 64)))))))
(check-sat)
(pop)

; obligation: deltaUnfoldSide_ensures_5 (postcondition `implies(lhsHeight == rhsHeight, result == 0)` holds on all exit paths)
(push)
(assert (or (and (bvsgt |lhsHeight| |rhsHeight|) (not (=> (= |lhsHeight| |rhsHeight|) (= (_ bv1 64) (_ bv0 64))))) (and (and (not (bvsgt |lhsHeight| |rhsHeight|)) (bvsgt |rhsHeight| |lhsHeight|)) (not (=> (= |lhsHeight| |rhsHeight|) (= (_ bv2 64) (_ bv0 64))))) (and (and (not (bvsgt |lhsHeight| |rhsHeight|)) (not (bvsgt |rhsHeight| |lhsHeight|))) (not (=> (= |lhsHeight| |rhsHeight|) (= (_ bv0 64) (_ bv0 64)))))))
(check-sat)
(pop)
