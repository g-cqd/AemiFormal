; id: partitionChunkSize
; claim: formal contract and trap-freedom proof for LeanChecker.partitionChunkSize(total:workers:)
; expect: sat unsat unsat unsat unsat unsat
(set-logic QF_BV)
(declare-const |total| (_ BitVec 64))
(declare-const |workers| (_ BitVec 64))

; obligation: partitionChunkSize_non_vacuity (preconditions of `LeanChecker.partitionChunkSize(total:workers:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |total| (_ bv1 64)) (bvsge |workers| (_ bv1 64)) (bvsle |workers| |total|) (bvsle |total| (_ bv1000000000 64))))
(check-sat)
(pop)

; obligation: partitionChunkSize_trap-freedom_1 (checked `+` does not overflow)
(push)
(assert (and (and (bvsge |total| (_ bv1 64)) (bvsge |workers| (_ bv1 64)) (bvsle |workers| |total|) (bvsle |total| (_ bv1000000000 64))) (not (= (bvadd ((_ sign_extend 1) |total|) ((_ sign_extend 1) |workers|)) ((_ sign_extend 1) ((_ extract 63 0) (bvadd ((_ sign_extend 1) |total|) ((_ sign_extend 1) |workers|))))))))
(check-sat)
(pop)

; obligation: partitionChunkSize_trap-freedom_2 (checked `-` does not overflow)
(push)
(assert (and (and (bvsge |total| (_ bv1 64)) (bvsge |workers| (_ bv1 64)) (bvsle |workers| |total|) (bvsle |total| (_ bv1000000000 64))) (not (= (bvsub ((_ sign_extend 1) (bvadd |total| |workers|)) ((_ sign_extend 1) (_ bv1 64))) ((_ sign_extend 1) ((_ extract 63 0) (bvsub ((_ sign_extend 1) (bvadd |total| |workers|)) ((_ sign_extend 1) (_ bv1 64)))))))))
(check-sat)
(pop)

; obligation: partitionChunkSize_trap-freedom_3 (checked `/` has non-zero divisor and no MIN / -1 overflow)
(push)
(assert (and (and (bvsge |total| (_ bv1 64)) (bvsge |workers| (_ bv1 64)) (bvsle |workers| |total|) (bvsle |total| (_ bv1000000000 64))) (not (and (not (= |workers| (_ bv0 64))) (not (and (= (bvsub (bvadd |total| |workers|) (_ bv1 64)) #x8000000000000000) (= |workers| (bvneg (_ bv1 64)))))))))
(check-sat)
(pop)

; obligation: partitionChunkSize_ensures_1 (postcondition `result >= 1` holds on all exit paths)
(push)
(assert (and (and (bvsge |total| (_ bv1 64)) (bvsge |workers| (_ bv1 64)) (bvsle |workers| |total|) (bvsle |total| (_ bv1000000000 64))) (not (bvsge (bvsdiv (bvsub (bvadd |total| |workers|) (_ bv1 64)) |workers|) (_ bv1 64)))))
(check-sat)
(pop)

; obligation: partitionChunkSize_ensures_2 (postcondition `result <= total` holds on all exit paths)
(push)
(assert (and (and (bvsge |total| (_ bv1 64)) (bvsge |workers| (_ bv1 64)) (bvsle |workers| |total|) (bvsle |total| (_ bv1000000000 64))) (not (bvsle (bvsdiv (bvsub (bvadd |total| |workers|) (_ bv1 64)) |workers|) |total|))))
(check-sat)
(pop)
