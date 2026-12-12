; id: canPushFrame
; claim: formal contract and trap-freedom proof for LeanIRInterpreter.canPushFrame(depth:maxDepth:)
; expect: sat unsat unsat
(set-logic QF_BV)
(declare-const |depth| (_ BitVec 64))
(declare-const |maxDepth| (_ BitVec 64))

; obligation: canPushFrame_non_vacuity (preconditions of `LeanIRInterpreter.canPushFrame(depth:maxDepth:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |depth| (_ bv0 64)) (bvsge |maxDepth| (_ bv0 64))))
(check-sat)
(pop)

; obligation: canPushFrame_ensures_1 (postcondition `implies(result, depth < maxDepth)` holds on all exit paths)
(push)
(assert (and (and (bvsge |depth| (_ bv0 64)) (bvsge |maxDepth| (_ bv0 64))) (not (=> (bvslt |depth| |maxDepth|) (bvslt |depth| |maxDepth|)))))
(check-sat)
(pop)

; obligation: canPushFrame_ensures_2 (postcondition `implies(depth >= maxDepth, !result)` holds on all exit paths)
(push)
(assert (and (and (bvsge |depth| (_ bv0 64)) (bvsge |maxDepth| (_ bv0 64))) (not (=> (bvsge |depth| |maxDepth|) (not (bvslt |depth| |maxDepth|))))))
(check-sat)
(pop)
