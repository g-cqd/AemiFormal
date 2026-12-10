; id: minLowLink
; claim: formal contract and trap-freedom proof for TarjanSCC.minLowLink(_:_:)
; expect: sat unsat unsat unsat
(set-logic QF_BV)
(declare-const |a| (_ BitVec 64))
(declare-const |b| (_ BitVec 64))

; obligation: minLowLink_non_vacuity (preconditions of `TarjanSCC.minLowLink(_:_:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))))
(check-sat)
(pop)

; obligation: minLowLink_ensures_1 (postcondition `result <= a` holds on all exit paths)
(push)
(assert (or (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (bvsle |a| |b|)) (not (bvsle |a| |a|))) (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (not (bvsle |a| |b|))) (not (bvsle |b| |a|)))))
(check-sat)
(pop)

; obligation: minLowLink_ensures_2 (postcondition `result <= b` holds on all exit paths)
(push)
(assert (or (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (bvsle |a| |b|)) (not (bvsle |a| |b|))) (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (not (bvsle |a| |b|))) (not (bvsle |b| |b|)))))
(check-sat)
(pop)

; obligation: minLowLink_ensures_3 (postcondition `result == a || result == b` holds on all exit paths)
(push)
(assert (or (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (bvsle |a| |b|)) (not (or (= |a| |a|) (= |a| |b|)))) (and (and (and (bvsge |a| (_ bv0 64)) (bvsge |b| (_ bv0 64))) (not (bvsle |a| |b|))) (not (or (= |b| |a|) (= |b| |b|))))))
(check-sat)
(pop)
