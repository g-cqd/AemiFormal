; id: isValidOLeanOffset
; claim: formal contract and trap-freedom proof for LeanOLeanReader.isValidOLeanOffset(_:fileCount:)
; expect: sat unsat unsat unsat unsat unsat unsat
(set-logic QF_BV)
(declare-const |offset| (_ BitVec 64))
(declare-const |fileCount| (_ BitVec 64))

; obligation: isValidOLeanOffset_non_vacuity (preconditions of `LeanOLeanReader.isValidOLeanOffset(_:fileCount:)` are satisfiable (non-vacuous))
(push)
(assert (and (bvsge |fileCount| (_ bv0 64)) (bvsle |fileCount| (_ bv1073741824 64))))
(check-sat)
(pop)

; obligation: isValidOLeanOffset_trap-freedom_1 (checked `-` does not overflow)
(push)
(assert (and (and (and (bvsge |fileCount| (_ bv0 64)) (bvsle |fileCount| (_ bv1073741824 64))) (and (bvsge |offset| (_ bv96 64)) (bvsge |fileCount| (_ bv8 64)))) (not (= (bvsub ((_ sign_extend 1) |fileCount|) ((_ sign_extend 1) (_ bv8 64))) ((_ sign_extend 1) ((_ extract 63 0) (bvsub ((_ sign_extend 1) |fileCount|) ((_ sign_extend 1) (_ bv8 64)))))))))
(check-sat)
(pop)

; obligation: isValidOLeanOffset_ensures_1 (postcondition `implies(result, offset >= 96)` holds on all exit paths)
(push)
(assert (and (and (bvsge |fileCount| (_ bv0 64)) (bvsle |fileCount| (_ bv1073741824 64))) (not (=> (and (and (and (bvsge |offset| (_ bv96 64)) (bvsge |fileCount| (_ bv8 64))) (bvsle |offset| (bvsub |fileCount| (_ bv8 64)))) (= (bvand |offset| (_ bv7 64)) (_ bv0 64))) (bvsge |offset| (_ bv96 64))))))
(check-sat)
(pop)

; obligation: isValidOLeanOffset_ensures_2 (postcondition `implies(result, fileCount >= 8)` holds on all exit paths)
(push)
(assert (and (and (bvsge |fileCount| (_ bv0 64)) (bvsle |fileCount| (_ bv1073741824 64))) (not (=> (and (and (and (bvsge |offset| (_ bv96 64)) (bvsge |fileCount| (_ bv8 64))) (bvsle |offset| (bvsub |fileCount| (_ bv8 64)))) (= (bvand |offset| (_ bv7 64)) (_ bv0 64))) (bvsge |fileCount| (_ bv8 64))))))
(check-sat)
(pop)

; obligation: isValidOLeanOffset_ensures_3 (postcondition `implies(result, offset <= fileCount - 8)` holds on all exit paths)
(push)
(assert (and (and (bvsge |fileCount| (_ bv0 64)) (bvsle |fileCount| (_ bv1073741824 64))) (not (=> (and (and (and (bvsge |offset| (_ bv96 64)) (bvsge |fileCount| (_ bv8 64))) (bvsle |offset| (bvsub |fileCount| (_ bv8 64)))) (= (bvand |offset| (_ bv7 64)) (_ bv0 64))) (bvsle |offset| (bvsub |fileCount| (_ bv8 64)))))))
(check-sat)
(pop)

; obligation: isValidOLeanOffset_ensures_4 (postcondition `implies(result, (offset & 7) == 0)` holds on all exit paths)
(push)
(assert (and (and (bvsge |fileCount| (_ bv0 64)) (bvsle |fileCount| (_ bv1073741824 64))) (not (=> (and (and (and (bvsge |offset| (_ bv96 64)) (bvsge |fileCount| (_ bv8 64))) (bvsle |offset| (bvsub |fileCount| (_ bv8 64)))) (= (bvand |offset| (_ bv7 64)) (_ bv0 64))) (= (bvand |offset| (_ bv7 64)) (_ bv0 64))))))
(check-sat)
(pop)

; obligation: isValidOLeanOffset_trap-freedom_2 (checked `-` does not overflow)
(push)
(assert (and (and (and (bvsge |fileCount| (_ bv0 64)) (bvsle |fileCount| (_ bv1073741824 64))) (and (and (and (bvsge |offset| (_ bv96 64)) (bvsge |fileCount| (_ bv8 64))) (bvsle |offset| (bvsub |fileCount| (_ bv8 64)))) (= (bvand |offset| (_ bv7 64)) (_ bv0 64)))) (not (= (bvsub ((_ sign_extend 1) |fileCount|) ((_ sign_extend 1) (_ bv8 64))) ((_ sign_extend 1) ((_ extract 63 0) (bvsub ((_ sign_extend 1) |fileCount|) ((_ sign_extend 1) (_ bv8 64)))))))))
(check-sat)
(pop)
