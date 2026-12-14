; id: budgetRemaining
; claim: formal contract and trap-freedom proof for Budget.budgetRemaining(limit:used:)
; expect: sat unsat unsat unsat unsat unsat
(set-logic QF_BV)
(declare-const |limit| (_ BitVec 64))
(declare-const |used| (_ BitVec 64))

; obligation: budgetRemaining_non_vacuity (preconditions of `Budget.budgetRemaining(limit:used:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |limit| (_ bv0 64)) (bvsge |used| (_ bv0 64)) (bvsle |used| |limit|)))
(check-sat)
(pop)

; obligation: budgetRemaining_trap-freedom_1 (checked `-` does not overflow)
(push)
(assert (and (and (bvsge |limit| (_ bv0 64)) (bvsge |used| (_ bv0 64)) (bvsle |used| |limit|)) (not (= (bvsub ((_ sign_extend 1) |limit|) ((_ sign_extend 1) |used|)) ((_ sign_extend 1) ((_ extract 63 0) (bvsub ((_ sign_extend 1) |limit|) ((_ sign_extend 1) |used|))))))))
(check-sat)
(pop)

; obligation: budgetRemaining_ensures_1 (postcondition `result >= 0` holds on all exit paths)
(push)
(assert (and (and (bvsge |limit| (_ bv0 64)) (bvsge |used| (_ bv0 64)) (bvsle |used| |limit|)) (not (bvsge (bvsub |limit| |used|) (_ bv0 64)))))
(check-sat)
(pop)

; obligation: budgetRemaining_ensures_2 (postcondition `result <= limit` holds on all exit paths)
(push)
(assert (and (and (bvsge |limit| (_ bv0 64)) (bvsge |used| (_ bv0 64)) (bvsle |used| |limit|)) (not (bvsle (bvsub |limit| |used|) |limit|))))
(check-sat)
(pop)

; obligation: budgetRemaining_ensures_3 (postcondition `result + used == limit` holds on all exit paths)
(push)
(assert (and (and (bvsge |limit| (_ bv0 64)) (bvsge |used| (_ bv0 64)) (bvsle |used| |limit|)) (not (= (bvadd (bvsub |limit| |used|) |used|) |limit|))))
(check-sat)
(pop)

; obligation: budgetRemaining_trap-freedom_2 (checked `+` does not overflow)
(push)
(assert (and (and (bvsge |limit| (_ bv0 64)) (bvsge |used| (_ bv0 64)) (bvsle |used| |limit|)) (not (= (bvadd ((_ sign_extend 1) (bvsub |limit| |used|)) ((_ sign_extend 1) |used|)) ((_ sign_extend 1) ((_ extract 63 0) (bvadd ((_ sign_extend 1) (bvsub |limit| |used|)) ((_ sign_extend 1) |used|))))))))
(check-sat)
(pop)
