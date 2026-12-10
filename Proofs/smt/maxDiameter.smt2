; id: maxDiameter
; claim: Profile v1 contract and trap-freedom proof for TLCChecker.maxDiameter(current:depth:)
; expect: sat unsat unsat
(set-logic QF_BV)
(declare-const |current| (_ BitVec 64))
(declare-const |depth| (_ BitVec 64))

; obligation: maxDiameter_non_vacuity (preconditions of `TLCChecker.maxDiameter(current:depth:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |current| (_ bv0 64)) (bvsge |depth| (_ bv0 64))))
(check-sat)
(pop)

; obligation: maxDiameter_ensures_1 (postcondition `result >= current` holds on all exit paths)
(push)
(assert (or (and (and (and (bvsge |current| (_ bv0 64)) (bvsge |depth| (_ bv0 64))) (bvsgt |depth| |current|)) (not (bvsge |depth| |current|))) (and (and (and (bvsge |current| (_ bv0 64)) (bvsge |depth| (_ bv0 64))) (not (bvsgt |depth| |current|))) (not (bvsge |current| |current|)))))
(check-sat)
(pop)

; obligation: maxDiameter_ensures_2 (postcondition `result >= depth` holds on all exit paths)
(push)
(assert (or (and (and (and (bvsge |current| (_ bv0 64)) (bvsge |depth| (_ bv0 64))) (bvsgt |depth| |current|)) (not (bvsge |depth| |depth|))) (and (and (and (bvsge |current| (_ bv0 64)) (bvsge |depth| (_ bv0 64))) (not (bvsgt |depth| |current|))) (not (bvsge |current| |depth|)))))
(check-sat)
(pop)
