; id: slotIndex
; claim: Profile v1 contract and trap-freedom proof for Fingerprint128.slotIndex(hashLo:capacity:)
; expect: sat unsat
(set-logic QF_BV)
(declare-const |hashLo| (_ BitVec 64))
(declare-const |capacity| (_ BitVec 64))

; obligation: slotIndex_non_vacuity (preconditions of `Fingerprint128.slotIndex(hashLo:capacity:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvugt |capacity| (_ bv0 64)) (= (bvand |capacity| (bvsub |capacity| (_ bv1 64))) (_ bv0 64))))
(check-sat)
(pop)

; obligation: slotIndex_ensures_1 (postcondition `result < capacity` holds on all exit paths)
(push)
(assert (and (and (bvugt |capacity| (_ bv0 64)) (= (bvand |capacity| (bvsub |capacity| (_ bv1 64))) (_ bv0 64))) (not (bvult (bvand |hashLo| (bvsub |capacity| (_ bv1 64))) |capacity|))))
(check-sat)
(pop)
