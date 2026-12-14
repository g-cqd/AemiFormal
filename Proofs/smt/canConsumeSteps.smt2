; id: canConsumeSteps
; claim: formal contract and trap-freedom proof for Budget.canConsumeSteps(limit:used:delta:)
; expect: sat unsat unsat unsat
(set-logic QF_BV)
(declare-const |limit| (_ BitVec 64))
(declare-const |used| (_ BitVec 64))
(declare-const |delta| (_ BitVec 64))

; obligation: canConsumeSteps_non_vacuity (preconditions of `Budget.canConsumeSteps(limit:used:delta:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |limit| (_ bv0 64)) (bvsge |used| (_ bv0 64)) (bvsle |used| |limit|) (bvsge |delta| (_ bv0 64))))
(check-sat)
(pop)

; obligation: canConsumeSteps_trap-freedom_1 (checked `-` does not overflow)
(push)
(assert (and (and (bvsge |limit| (_ bv0 64)) (bvsge |used| (_ bv0 64)) (bvsle |used| |limit|) (bvsge |delta| (_ bv0 64))) (not (= (bvsub ((_ sign_extend 1) |limit|) ((_ sign_extend 1) |used|)) ((_ sign_extend 1) ((_ extract 63 0) (bvsub ((_ sign_extend 1) |limit|) ((_ sign_extend 1) |used|))))))))
(check-sat)
(pop)

; obligation: canConsumeSteps_ensures_1 (postcondition `implies(result, delta <= limit - used)` holds on all exit paths)
(push)
(assert (and (and (bvsge |limit| (_ bv0 64)) (bvsge |used| (_ bv0 64)) (bvsle |used| |limit|) (bvsge |delta| (_ bv0 64))) (not (=> (bvsle |delta| (bvsub |limit| |used|)) (bvsle |delta| (bvsub |limit| |used|))))))
(check-sat)
(pop)

; obligation: canConsumeSteps_trap-freedom_2 (checked `-` does not overflow)
(push)
(assert (and (and (and (bvsge |limit| (_ bv0 64)) (bvsge |used| (_ bv0 64)) (bvsle |used| |limit|) (bvsge |delta| (_ bv0 64))) (bvsle |delta| (bvsub |limit| |used|))) (not (= (bvsub ((_ sign_extend 1) |limit|) ((_ sign_extend 1) |used|)) ((_ sign_extend 1) ((_ extract 63 0) (bvsub ((_ sign_extend 1) |limit|) ((_ sign_extend 1) |used|))))))))
(check-sat)
(pop)
