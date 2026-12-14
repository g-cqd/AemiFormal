import FormalSAT
import FormalSupport
import Testing

@Suite("FormalSAT Soundness Regressions (Audit F01–F03, F12–F13, H1–H3)")
struct FormalSATSoundnessTests {
    @Test(
        "F01: signed bounds with equality, unsigned edges, or addition wrap never narrow into false UNSAT",
        arguments: [
            (
                "b2-ule-big-then-signed",
                """
                (set-logic QF_BV)
                (declare-const x (_ BitVec 32))
                (declare-const y (_ BitVec 32))
                (assert (bvule x #xFFFFFFF0))
                (assert (bvsle x y))
                (assert (bvsle y #x0000000A))
                (assert (bvslt y #x00000000))
                (check-sat)
                """
            ),
            (
                "b3-ule-signed-cap",
                """
                (set-logic QF_BV)
                (declare-const a (_ BitVec 32))
                (declare-const b (_ BitVec 32))
                (assert (bvsle b #x0000000A))
                (assert (bvule a b))
                (assert (bvugt a #x000000FF))
                (check-sat)
                """
            ),
            (
                "b4-eq-signed-cap",
                """
                (set-logic QF_BV)
                (declare-const a (_ BitVec 32))
                (declare-const b (_ BitVec 32))
                (assert (bvsle b #x0000000A))
                (assert (= a b))
                (assert (bvslt a #x00000000))
                (check-sat)
                """
            ),
            (
                "b6-add-wrap",
                """
                (set-logic QF_BV)
                (declare-const s (_ BitVec 32))
                (declare-const d (_ BitVec 32))
                (declare-const e (_ BitVec 32))
                (assert (bvule s #x7FFFFFFF))
                (assert (= d (bvadd s #x00000001)))
                (assert (bvsle d e))
                (assert (bvsle e #x00000005))
                (assert (bvslt e #x00000000))
                (check-sat)
                """
            ),
            (
                "b7-implication-antecedent",
                """
                (set-logic QF_BV)
                (declare-const a (_ BitVec 32))
                (declare-const b (_ BitVec 32))
                (assert (not (=> (and (bvsle b #x0000000A) (= a b)) (bvsge a #x00000000))))
                (check-sat)
                """
            )
        ]
    )
    func f01IntervalNarrowingSoundness(name: String, script: String) throws {
        var budget = Budget(maxSteps: 5_000_000, maxNodes: 500_000)
        let results = try SMTSolver.run(source: script, budget: &budget)
        #expect(results == [.sat], "Expected sat for \(name), got \(results)")
    }
}
