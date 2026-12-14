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

        // Report #3: Int.max extend must never SIGTRAP, concat must enforce maxBitVecWidth, +8 rejected
        let zextIntMax = "(set-logic QF_BV) (assert (= ((_ zero_extend 9223372036854775807) #x01) #x01)) (check-sat)"
        var b4 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(throws: SATError.self) { _ = try SMTSolver.run(source: zextIntMax, budget: &b4) }

        let plusWidth = "(set-logic QF_BV) (declare-const x (_ BitVec +8)) (check-sat)"
        var b5 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(throws: SATError.self) { _ = try SMTSolver.run(source: plusWidth, budget: &b5) }

        var concatBody = "(let ((a0 #x01)) "
        for i in 1 ... 16 { concatBody += "(let ((a\(i) (concat a\(i - 1) a\(i - 1)))) " }
        concatBody += "(= a16 a16)" + String(repeating: ")", count: 17)
        let concatBomb = "(set-logic QF_BV) (assert \(concatBody)) (check-sat)"
        var b6 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(throws: SATError.self) { _ = try SMTSolver.run(source: concatBomb, budget: &b6) }

        let decDos =
            "(set-logic QF_BV) (assert (= (_ bv\(String(repeating: "9", count: 2000)) 65536) (_ bv0 65536))) (check-sat)"
        var b7 = Budget(maxSteps: 5000, maxNodes: 100_000)
        #expect(throws: SATError.self) { _ = try SMTSolver.run(source: decDos, budget: &b7) }
    }

    @Test("F02: n-ary associative BV/Bool ops, chainable =, pairwise distinct, and strict arity validation")
    func f02OperatorArityAndNarySemantics() throws {
        // 1. ignored-third: (not (= (bvadd a b c) (bvadd a b))) must be SAT on both fast and certified paths!
        let ignoredThird = """
            (set-logic QF_BV)
            (declare-const a (_ BitVec 4))
            (declare-const b (_ BitVec 4))
            (declare-const c (_ BitVec 4))
            (assert (not (= (bvadd a b c) (bvadd a b))))
            (check-sat)
            """
        var b1 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: ignoredThird, budget: &b1) == [.sat])
        var b2 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.checkCertified(source: ignoredThird, budget: &b2).result == .sat)

        // 2. Left-associative n-ary BV ops + concat + chainable = + pairwise distinct (all UNSAT)
        let naryUnsatCases: [(String, String)] = [
            (
                "bvadd",
                "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (declare-const c (_ BitVec 4)) (assert (not (= (bvadd a b c) (bvadd (bvadd a b) c)))) (check-sat)"
            ),
            (
                "bvmul",
                "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (declare-const c (_ BitVec 4)) (assert (not (= (bvmul a b c) (bvmul (bvmul a b) c)))) (check-sat)"
            ),
            (
                "bvand",
                "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (declare-const c (_ BitVec 4)) (assert (not (= (bvand a b c) (bvand (bvand a b) c)))) (check-sat)"
            ),
            (
                "bvor",
                "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (declare-const c (_ BitVec 4)) (assert (not (= (bvor a b c) (bvor (bvor a b) c)))) (check-sat)"
            ),
            (
                "bvxor",
                "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (declare-const c (_ BitVec 4)) (assert (not (= (bvxor a b c) (bvxor (bvxor a b) c)))) (check-sat)"
            ),
            (
                "concat",
                "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (declare-const c (_ BitVec 4)) (assert (not (= (concat a b c) (concat (concat a b) c)))) (check-sat)"
            ),
            (
                "chainable-eq",
                "(declare-const a Bool) (declare-const b Bool) (declare-const c Bool) (assert (not (= (= a b c) (and (= a b) (= b c))))) (check-sat)"
            ),
            (
                "pairwise-distinct-bool",
                "(declare-const a Bool) (declare-const b Bool) (declare-const c Bool) (assert (distinct a b c)) (check-sat)"
            )
        ]
        for (name, script) in naryUnsatCases {
            var b = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
            #expect(try SMTSolver.run(source: script, budget: &b) == [.unsat], "Expected unsat for \(name)")
        }

        // 3. Pairwise distinct on 2-bit BV with 3 vars is SAT, and a == c must violate (distinct a b c)
        let pairwiseBV = """
            (declare-const a (_ BitVec 2))
            (declare-const b (_ BitVec 2))
            (declare-const c (_ BitVec 2))
            (assert (distinct a b c))
            (assert (= a c))
            (check-sat)
            """
        var bp = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: pairwiseBV, budget: &bp) == [.unsat])

        // 4. Unary identity ops allowed (and/bvadd/concat/distinct/xor with 1 arg)
        let unaryValid = """
            (declare-const a (_ BitVec 4))
            (declare-const p Bool)
            (assert (and p))
            (assert (xor p))
            (assert (distinct a))
            (assert (= (bvadd a) a))
            (assert (= (concat a) a))
            (check-sat)
            """
        var bu = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: unaryValid, budget: &bu) == [.sat])

        // 5. Malformed arities MUST be rejected
        let invalidArityCases: [String] = [
            "(declare-const p Bool) (assert (and)) (check-sat)",
            "(declare-const p Bool) (assert (or)) (check-sat)",
            "(declare-const p Bool) (declare-const q Bool) (assert (not p q)) (check-sat)",
            "(declare-const a (_ BitVec 4)) (assert (= (bvadd) a)) (check-sat)",
            "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (assert (bvult a b a)) (check-sat)",
            "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (assert (= (bvsub a b b) a)) (check-sat)",
            "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (assert (= (bvshl a b b) a)) (check-sat)",
            "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (assert (= (bvudiv a b b) a)) (check-sat)",
            "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (assert (= (bvnot a b) a)) (check-sat)",
            "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (assert (= (bvneg a b) a)) (check-sat)",
            "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (assert (= ((_ extract 1 0) a b) #b00)) (check-sat)",
            "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (assert (= ((_ zero_extend 1) a b) #b00000)) (check-sat)",
            "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (assert (= (select ((as const (Array (_ BitVec 4) (_ BitVec 4))) a) a b) a)) (check-sat)"
        ]
        for bad in invalidArityCases {
            var b = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
            #expect(throws: SATError.self, "Expected arity error for: \(bad)") {
                _ = try SMTSolver.run(source: bad, budget: &b)
            }
        }
    }
}
