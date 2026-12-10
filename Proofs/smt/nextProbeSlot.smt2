; id: nextProbeSlot
; claim: Profile v1 contract and trap-freedom proof for Fingerprint128.nextProbeSlot(slot:capacity:)
; expect: sat unsat
(set-logic QF_BV)
(declare-const |slot| (_ BitVec 64))
(declare-const |capacity| (_ BitVec 64))

; obligation: nextProbeSlot_non_vacuity (preconditions of `Fingerprint128.nextProbeSlot(slot:capacity:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvugt |capacity| (_ bv0 64)) (= (bvand |capacity| (bvsub |capacity| (_ bv1 64))) (_ bv0 64)) (bvult |slot| |capacity|)))
(check-sat)
(pop)

; obligation: nextProbeSlot_ensures_1 (postcondition `result < capacity` holds on all exit paths)
(push)
(assert (and (and (bvugt |capacity| (_ bv0 64)) (= (bvand |capacity| (bvsub |capacity| (_ bv1 64))) (_ bv0 64)) (bvult |slot| |capacity|)) (not (bvult (bvand (bvadd |slot| (_ bv1 64)) (bvsub |capacity| (_ bv1 64))) |capacity|))))
(check-sat)
(pop)
