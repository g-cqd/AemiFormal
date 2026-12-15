; id: searchMidpoint
; claim: formal contract and trap-freedom proof for LineMap.searchMidpoint(lo:hi:)
; expect: sat unsat unsat unsat unsat unsat
(set-logic QF_BV)
(declare-const |lo| (_ BitVec 64))
(declare-const |hi| (_ BitVec 64))

; obligation: searchMidpoint_non_vacuity (preconditions of `LineMap.searchMidpoint(lo:hi:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |lo| (_ bv0 64)) (bvsle |lo| |hi|)))
(check-sat)
(pop)

; obligation: searchMidpoint_trap-freedom_1 (checked `-` does not overflow)
(push)
(assert (and (and (bvsge |lo| (_ bv0 64)) (bvsle |lo| |hi|)) (not (= (bvsub ((_ sign_extend 1) |hi|) ((_ sign_extend 1) |lo|)) ((_ sign_extend 1) ((_ extract 63 0) (bvsub ((_ sign_extend 1) |hi|) ((_ sign_extend 1) |lo|))))))))
(check-sat)
(pop)

; obligation: searchMidpoint_trap-freedom_2 (shift amount is within 0..<64)
(push)
(assert (and (and (bvsge |lo| (_ bv0 64)) (bvsle |lo| |hi|)) (not (and (bvsge (_ bv1 64) (_ bv0 64)) (bvslt (_ bv1 64) (_ bv64 64))))))
(check-sat)
(pop)

; obligation: searchMidpoint_trap-freedom_3 (checked `+` does not overflow)
(push)
(assert (and (and (bvsge |lo| (_ bv0 64)) (bvsle |lo| |hi|)) (not (= (bvadd ((_ sign_extend 1) |lo|) ((_ sign_extend 1) (ite (bvsge (_ bv1 64) (_ bv0 64)) (ite (bvslt (_ bv1 64) (_ bv64 64)) (bvashr (bvsub |hi| |lo|) (_ bv1 64)) (ite (bvslt (bvsub |hi| |lo|) (_ bv0 64)) (bvnot (_ bv0 64)) (_ bv0 64))) (ite (bvult (bvneg (_ bv1 64)) (_ bv64 64)) (bvshl (bvsub |hi| |lo|) (bvneg (_ bv1 64))) (_ bv0 64))))) ((_ sign_extend 1) ((_ extract 63 0) (bvadd ((_ sign_extend 1) |lo|) ((_ sign_extend 1) (ite (bvsge (_ bv1 64) (_ bv0 64)) (ite (bvslt (_ bv1 64) (_ bv64 64)) (bvashr (bvsub |hi| |lo|) (_ bv1 64)) (ite (bvslt (bvsub |hi| |lo|) (_ bv0 64)) (bvnot (_ bv0 64)) (_ bv0 64))) (ite (bvult (bvneg (_ bv1 64)) (_ bv64 64)) (bvshl (bvsub |hi| |lo|) (bvneg (_ bv1 64))) (_ bv0 64)))))))))))
(check-sat)
(pop)

; obligation: searchMidpoint_ensures_1 (postcondition `result >= lo` holds on all exit paths)
(push)
(assert (and (and (bvsge |lo| (_ bv0 64)) (bvsle |lo| |hi|)) (not (bvsge (bvadd |lo| (ite (bvsge (_ bv1 64) (_ bv0 64)) (ite (bvslt (_ bv1 64) (_ bv64 64)) (bvashr (bvsub |hi| |lo|) (_ bv1 64)) (ite (bvslt (bvsub |hi| |lo|) (_ bv0 64)) (bvnot (_ bv0 64)) (_ bv0 64))) (ite (bvult (bvneg (_ bv1 64)) (_ bv64 64)) (bvshl (bvsub |hi| |lo|) (bvneg (_ bv1 64))) (_ bv0 64)))) |lo|))))
(check-sat)
(pop)

; obligation: searchMidpoint_ensures_2 (postcondition `result <= hi` holds on all exit paths)
(push)
(assert (and (and (bvsge |lo| (_ bv0 64)) (bvsle |lo| |hi|)) (not (bvsle (bvadd |lo| (ite (bvsge (_ bv1 64) (_ bv0 64)) (ite (bvslt (_ bv1 64) (_ bv64 64)) (bvashr (bvsub |hi| |lo|) (_ bv1 64)) (ite (bvslt (bvsub |hi| |lo|) (_ bv0 64)) (bvnot (_ bv0 64)) (_ bv0 64))) (ite (bvult (bvneg (_ bv1 64)) (_ bv64 64)) (bvshl (bvsub |hi| |lo|) (bvneg (_ bv1 64))) (_ bv0 64)))) |hi|))))
(check-sat)
(pop)
