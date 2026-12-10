; id: levelMax
; claim: Profile v1 contract and trap-freedom proof for LeanLevel.levelMax(_:_:)
; expect: sat unsat unsat unsat
(set-logic QF_BV)
(declare-const |a| (_ BitVec 64))
(declare-const |b| (_ BitVec 64))

; obligation: levelMax_non_vacuity (preconditions of `LeanLevel.levelMax(_:_:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))))
(check-sat)
(pop)

; obligation: levelMax_ensures_1 (postcondition `result >= a` holds on all exit paths)
(push)
(assert (or (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (bvsge |a| |b|)) (not (bvsge |a| |a|))) (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (not (bvsge |a| |b|))) (not (bvsge |b| |a|)))))
(check-sat)
(pop)

; obligation: levelMax_ensures_2 (postcondition `result >= b` holds on all exit paths)
(push)
(assert (or (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (bvsge |a| |b|)) (not (bvsge |a| |b|))) (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (not (bvsge |a| |b|))) (not (bvsge |b| |b|)))))
(check-sat)
(pop)

; obligation: levelMax_ensures_3 (postcondition `result == a || result == b` holds on all exit paths)
(push)
(assert (or (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (bvsge |a| |b|)) (not (or (= |a| |a|) (= |a| |b|)))) (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (not (bvsge |a| |b|))) (not (or (= |b| |a|) (= |b| |b|))))))
(check-sat)
(pop)
