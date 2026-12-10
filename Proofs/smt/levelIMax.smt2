; id: levelIMax
; claim: Profile v1 contract and trap-freedom proof for LeanLevel.levelIMax(_:_:)
; expect: sat unsat unsat
(set-logic QF_BV)
(declare-const |a| (_ BitVec 64))
(declare-const |b| (_ BitVec 64))

; obligation: levelIMax_non_vacuity (preconditions of `LeanLevel.levelIMax(_:_:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))))
(check-sat)
(pop)

; obligation: levelIMax_ensures_1 (postcondition `implies(b == 0, result == 0)` holds on all exit paths)
(push)
(assert (or (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (= |b| (_ bv0 64))) (not (=> (= |b| (_ bv0 64)) (= (_ bv0 64) (_ bv0 64))))) (and (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (not (= |b| (_ bv0 64)))) (bvsge |a| |b|)) (not (=> (= |b| (_ bv0 64)) (= |a| (_ bv0 64))))) (and (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (not (= |b| (_ bv0 64)))) (not (bvsge |a| |b|))) (not (=> (= |b| (_ bv0 64)) (= |b| (_ bv0 64)))))))
(check-sat)
(pop)

; obligation: levelIMax_ensures_2 (postcondition `implies(b > 0, result >= a && result >= b)` holds on all exit paths)
(push)
(assert (or (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (= |b| (_ bv0 64))) (not (=> (bvsgt |b| (_ bv0 64)) (and (bvsge (_ bv0 64) |a|) (bvsge (_ bv0 64) |b|))))) (and (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (not (= |b| (_ bv0 64)))) (bvsge |a| |b|)) (not (=> (bvsgt |b| (_ bv0 64)) (and (bvsge |a| |a|) (bvsge |a| |b|))))) (and (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (not (= |b| (_ bv0 64)))) (not (bvsge |a| |b|))) (not (=> (bvsgt |b| (_ bv0 64)) (and (bvsge |b| |a|) (bvsge |b| |b|)))))))
(check-sat)
(pop)
