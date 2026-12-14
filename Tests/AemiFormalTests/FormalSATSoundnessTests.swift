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

    @Test("F13: SMT-LIB string literals with parentheses and escaped quotes never inject commands")
    func f13StringLiteralLexing() throws {
        let injected = """
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (set-info :source ") (assert false) (set-info :x ")
            (set-info :note "escaped "" quote ) (assert false) (")
            (assert (not (= x #x00)))
            (check-sat)
            """
        var budget = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        let results = try SMTSolver.run(source: injected, budget: &budget)
        #expect(results == [.sat])

        let unterminated = """
            (set-logic QF_BV)
            (set-info :source "unterminated)
            (check-sat)
            """
        var b2 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(throws: SATError.self) {
            _ = try SMTSolver.run(source: unterminated, budget: &b2)
        }
    }

    @Test("RT-4: quoted symbols like |#x01| and |true| are never misinterpreted as literals")
    func rt4QuotedSymbolsNotLiterals() throws {
        let hexSym = """
            (set-logic QF_BV)
            (declare-const |#x01| (_ BitVec 8))
            (assert (= |#x01| #x02))
            (check-sat)
            """
        var b1 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: hexSym, budget: &b1) == [.sat])
        var b2 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.checkCertified(source: hexSym, budget: &b2).result == .sat)

        let boolSym = """
            (set-logic QF_BV)
            (declare-const |true| Bool)
            (assert (not |true|))
            (check-sat)
            """
        var b3 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: boolSym, budget: &b3) == [.sat])
    }

    @Test("RT-5: (exit) terminates script parsing/execution and ignores trailing commands")
    func rt5ExitCommandStopsScript() throws {
        let script = """
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (exit)
            (assert false)
            (check-sat)
            """
        var budget = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        let results = try SMTSolver.run(source: script, budget: &budget)
        #expect(results.isEmpty)
    }

    @Test("RT-6 & RT-7: huge BitVec widths and negative extend indices are rejected")
    func rt6AndRT7WidthAndIndexBounds() throws {
        let hugeConst = """
            (set-logic QF_BV)
            (assert (= (_ bv0 50000000) (_ bv0 50000000)))
            (check-sat)
            """
        var b1 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(throws: SATError.self) {
            _ = try SMTSolver.run(source: hugeConst, budget: &b1)
        }

        let negZext = """
            (set-logic QF_BV)
            (assert (= ((_ zero_extend -1) #x01) #x01))
            (check-sat)
            """
        var b2 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(throws: SATError.self) {
            _ = try SMTSolver.run(source: negZext, budget: &b2)
        }

        let negSext = """
            (set-logic QF_BV)
            (assert (= ((_ sign_extend -1) #x01) #x01))
            (check-sat)
            """
        var b3 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(throws: SATError.self) {
            _ = try SMTSolver.run(source: negSext, budget: &b3)
        }
    }
}
