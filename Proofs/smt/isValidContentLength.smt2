; id: isValidContentLength
; claim: formal contract and trap-freedom proof for FormalLSPTransport.isValidContentLength(_:maxBytes:)
; expect: sat unsat unsat
(set-logic QF_BV)
(declare-const |length| (_ BitVec 64))
(declare-const |maxBytes| (_ BitVec 64))

; obligation: isValidContentLength_non_vacuity (preconditions of `FormalLSPTransport.isValidContentLength(_:maxBytes:)` are satisfiable (non-vacuous))
(push)
(assert (bvsge |maxBytes| (_ bv0 64)))
(check-sat)
(pop)

; obligation: isValidContentLength_ensures_1 (postcondition `implies(result, length >= 0 && length <= maxBytes)` holds on all exit paths)
(push)
(assert (and (bvsge |maxBytes| (_ bv0 64)) (not (=> (and (bvsge |length| (_ bv0 64)) (bvsle |length| |maxBytes|)) (and (bvsge |length| (_ bv0 64)) (bvsle |length| |maxBytes|))))))
(check-sat)
(pop)

; obligation: isValidContentLength_ensures_2 (postcondition `implies(length < 0 || length > maxBytes, !result)` holds on all exit paths)
(push)
(assert (and (bvsge |maxBytes| (_ bv0 64)) (not (=> (or (bvslt |length| (_ bv0 64)) (bvsgt |length| |maxBytes|)) (not (and (bvsge |length| (_ bv0 64)) (bvsle |length| |maxBytes|)))))))
(check-sat)
(pop)
