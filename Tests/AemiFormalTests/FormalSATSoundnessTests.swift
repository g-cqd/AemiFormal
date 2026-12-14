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

        let binSym = """
            (set-logic QF_BV)
            (declare-const |#b0| (_ BitVec 1))
            (assert (= |#b0| #b1))
            (check-sat)
            """
        var b3 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: binSym, budget: &b3) == [.sat])

        let letTrue = "(set-logic QF_BV) (assert (let ((|true| false)) (not |true|))) (check-sat)"
        var b4 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: letTrue, budget: &b4) == [.sat])

        let redeclTrue = "(set-logic QF_BV) (declare-const |true| Bool) (assert (not |true|)) (check-sat)"
        var b5 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(throws: SATError.self) { _ = try SMTSolver.run(source: redeclTrue, budget: &b5) }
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

    @Test("F03: define-fun bodies are lexically scoped across both parameterized and 0-arg calls")
    func f03DefineFunLexicalScoping() throws {
        // capture-let-unsat: z3=sat
        let captureLetUnsat = """
            (set-logic QF_BV)
            (declare-const x (_ BitVec 4))
            (define-fun g ((p (_ BitVec 4))) (_ BitVec 4) x)
            (assert (let ((x (bvadd x #x1))) (distinct (g #x0) x)))
            (check-sat)
            """
        var b1 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: captureLetUnsat, budget: &b1) == [.sat])
        var b1c = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.checkCertified(source: captureLetUnsat, budget: &b1c).result == .sat)

        // capture-param-unsat: z3=sat
        let captureParamUnsat = """
            (set-logic QF_BV)
            (declare-const x (_ BitVec 4))
            (define-fun g ((p (_ BitVec 4))) (_ BitVec 4) x)
            (define-fun f ((x (_ BitVec 4))) Bool (distinct (g #x0) x))
            (assert (f (bvadd x #x1)))
            (check-sat)
            """
        var b2 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: captureParamUnsat, budget: &b2) == [.sat])

        // capture-let-sat: z3=unsat
        let captureLetSat = """
            (set-logic QF_BV)
            (declare-const x (_ BitVec 4))
            (define-fun g ((p (_ BitVec 4))) (_ BitVec 4) x)
            (assert (let ((x (bvadd x #x1))) (= (g #x0) x)))
            (check-sat)
            """
        var b3 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: captureLetSat, budget: &b3) == [.unsat])

        // 0-arg define-fun called inside shadowing let (Report #1 warning!)
        let zeroArgCapture = """
            (set-logic QF_BV)
            (declare-const x (_ BitVec 4))
            (define-fun g () (_ BitVec 4) x)
            (assert (let ((x (bvadd x #x1))) (distinct g x)))
            (check-sat)
            """
        var b4 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: zeroArgCapture, budget: &b4) == [.sat])

        // Parallel let bindings (let-parallel -> unsat, let-seq-unsat -> sat)
        let letParallel = """
            (set-logic QF_BV)
            (declare-const x (_ BitVec 4))
            (declare-const y (_ BitVec 4))
            (assert (distinct x y))
            (assert (let ((x y) (y x)) (= x y)))
            (check-sat)
            """
        var b5 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: letParallel, budget: &b5) == [.unsat])
    }

    @Test("H3, RT-1, RT-2, RT-8: sort checking, duplicate decls, subst with define-fun, and array sorts")
    func h3AndRedTeamSortAndSubstSoundness() throws {
        // Valid acyclic and cyclic define-fun equations that RT-2 broke via extractDefinitionalPlan
        let substDefAcyclic = """
            (set-logic QF_BV)
            (declare-const z (_ BitVec 8))
            (declare-const a (_ BitVec 8))
            (define-fun f ((p (_ BitVec 8))) (_ BitVec 8) z)
            (assert (= a (f #x00)))
            (assert (= z #x05))
            (assert (not (= a #x05)))
            (check-sat)
            """
        var ba = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: substDefAcyclic, budget: &ba) == [.unsat])

        let substDefCycle = """
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (define-fun f ((p (_ BitVec 8))) (_ BitVec 8) x)
            (assert (= x (bvadd (f #x00) #x01)))
            (check-sat)
            """
        var bc = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: substDefCycle, budget: &bc) == [.unsat])

        // Valid push/pop redeclaration
        let popDecl = """
            (set-logic QF_BV)
            (push 1)
            (declare-const x (_ BitVec 4))
            (assert (= x #x1))
            (pop 1)
            (declare-const x (_ BitVec 4))
            (assert (= x #x2))
            (check-sat)
            """
        var bp = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: popDecl, budget: &bp) == [.sat])

        // All of these MUST be rejected (H3, RT-1, RT-2, RT-8)
        let mustReject: [(String, String)] = [
            (
                "H3 def-sort-lie",
                "(set-logic QF_BV) (define-fun f () (_ BitVec 4) true) (assert (= #x0 #x0)) (check-sat)"
            ),
            (
                "H3 def-param-sort-lie",
                "(set-logic QF_BV) (define-fun f ((a (_ BitVec 8))) (_ BitVec 8) a) (assert (= (f #x1) #x1)) (check-sat)"
            ),
            (
                "H3 duplicate const",
                "(set-logic QF_BV) (declare-const x (_ BitVec 4)) (declare-const x (_ BitVec 4)) (check-sat)"
            ),
            (
                "H3 duplicate define-fun",
                "(set-logic QF_BV) (define-fun f () Bool true) (define-fun f () Bool false) (assert f) (check-sat)"
            ),
            (
                "H3 recursive define-fun",
                "(set-logic QF_BV) (define-fun f ((a Bool)) Bool (not (f a))) (assert (f true)) (check-sat)"
            ),
            ("RT-1 eq width mismatch", "(set-logic QF_BV) (assert (= #x00 #b0)) (check-sat)"),
            ("RT-1 distinct width mismatch", "(set-logic QF_BV) (assert (distinct #x00 #b0)) (check-sat)"),
            (
                "RT-1 bvmul width mismatch",
                "(set-logic QF_BV) (declare-const a (_ BitVec 16)) (assert (not (= (bvmul a #x00) #x00))) (check-sat)"
            ),
            ("RT-1 undeclared reflexive eq", "(set-logic QF_BV) (assert (not (= ghost ghost))) (check-sat)"),
            (
                "RT-2 subst sort mismatch",
                "(set-logic QF_BV) (declare-const a (_ BitVec 8)) (assert (= a true)) (check-sat)"
            ),
            (
                "RT-2 subst array mismatch",
                "(set-logic QF_ABV) (declare-const a (Array (_ BitVec 4) (_ BitVec 4))) (declare-const b (_ BitVec 8)) (assert (= a b)) (check-sat)"
            ),
            (
                "RT-8 const array bad default sort",
                "(set-logic QF_ABV) (declare-const a (Array (_ BitVec 4) (_ BitVec 8))) (assert (= a ((as const (Array (_ BitVec 4) (_ BitVec 8))) true))) (check-sat)"
            ),
            (
                "RT-8 select bad index sort",
                "(set-logic QF_ABV) (declare-const a (Array (_ BitVec 4) (_ BitVec 8))) (assert (= (select a #x00) #x00)) (check-sat)"
            ),
            ("Report #4 nary bvadd width mix", "(set-logic QF_BV) (assert (= (bvadd #x01 #x02 #b1) #x00)) (check-sat)"),
            ("RT-1 dead branch and ill-typed", "(set-logic QF_BV) (assert (and false #x01)) (check-sat)"),
            ("RT-1 dead branch or ill-typed", "(set-logic QF_BV) (assert (or true #x01)) (check-sat)")
        ]
        for (label, script) in mustReject {
            var b = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
            #expect(throws: SATError.self, "Expected rejection for \(label)") {
                _ = try SMTSolver.run(source: script, budget: &b)
            }
        }

        // Report #4: user function named `const_array` must NOT collide with `(as const ...)`
        let userConstArray = """
            (set-logic QF_UF)
            (declare-fun const_array (Bool) Bool)
            (assert (const_array true))
            (check-sat)
            """
        var bca = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: userConstArray, budget: &bca) == [.sat])

        // RT-3: deep balanced bvadd tree must stay linear and obey Budget
        func buildTree(_ depth: Int, _ idx: inout Int) -> String {
            if depth == 0 {
                let s = "v\(idx)"
                idx += 1
                return s
            }
            return "(bvadd \(buildTree(depth - 1, &idx)) \(buildTree(depth - 1, &idx)))"
        }
        var leafIdx = 0
        let treeExpr = buildTree(10, &leafIdx)
        var treeScript = "(set-logic QF_BV)\n"
        for i in 0 ..< leafIdx { treeScript += "(declare-const v\(i) (_ BitVec 4))\n" }
        treeScript += "(assert (= \(treeExpr) #x0))\n(check-sat)\n"
        var bTight = Budget(maxSteps: 2000, maxNodes: 100_000)
        #expect(throws: SATError.self) { _ = try SMTSolver.run(source: treeScript, budget: &bTight) }
        var bOk = Budget(maxSteps: 2_000_000, maxNodes: 200_000)
        #expect(try SMTSolver.run(source: treeScript, budget: &bOk) == [.sat])
    }

    @Test("F12: array equality obeys extensionality across stores, const-arrays, and distinct indices")
    func f12ArrayEqualityExtensionality() throws {
        // 1. eq-store-same-val -> sat (store a i v = a when select a i = v)
        let eqStoreSameVal = """
            (set-logic QF_ABV)
            (declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
            (declare-const i (_ BitVec 4))
            (declare-const v (_ BitVec 4))
            (assert (= (store a i v) a))
            (assert (= (select a i) v))
            (check-sat)
            """
        var b1 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: eqStoreSameVal, budget: &b1) == [.sat])

        // 2. eq-store-diff-val -> unsat (a = store a i v implies select a i = v)
        let eqStoreDiffVal = """
            (set-logic QF_ABV)
            (declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
            (declare-const i (_ BitVec 4))
            (declare-const v (_ BitVec 4))
            (assert (= (store a i v) a))
            (assert (distinct (select a i) v))
            (check-sat)
            """
        var b2 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: eqStoreDiffVal, budget: &b2) == [.unsat])

        // 3. neq-no-reads -> sat (two fresh arrays CAN differ without any select!)
        let neqNoReads = """
            (set-logic QF_ABV)
            (declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
            (declare-const b (Array (_ BitVec 4) (_ BitVec 4)))
            (assert (distinct a b))
            (check-sat)
            """
        var b3 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: neqNoReads, budget: &b3) == [.sat])

        // 4. eq-then-select -> unsat (a = b implies select a k = select b k for later select!)
        let eqThenSelect = """
            (set-logic QF_ABV)
            (declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
            (declare-const b (Array (_ BitVec 4) (_ BitVec 4)))
            (declare-const k (_ BitVec 4))
            (assert (= a b))
            (assert (distinct (select a k) (select b k)))
            (check-sat)
            """
        var b4 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: eqThenSelect, budget: &b4) == [.unsat])

        // 5. eq-store-commute -> unsat (independent stores commute under extensionality)
        let eqStoreCommute = """
            (set-logic QF_ABV)
            (declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
            (declare-const i (_ BitVec 4))
            (declare-const j (_ BitVec 4))
            (declare-const v (_ BitVec 4))
            (declare-const w (_ BitVec 4))
            (assert (distinct i j))
            (assert (distinct (store (store a i v) j w) (store (store a j w) i v)))
            (check-sat)
            """
        var b5 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: eqStoreCommute, budget: &b5) == [.unsat])

        // 6. eq-const-store -> unsat ((as const ...) #x0 = store ((as const ...) #x0) i #x0)
        let eqConstStore = """
            (set-logic QF_ABV)
            (declare-const i (_ BitVec 4))
            (assert (distinct
                ((as const (Array (_ BitVec 4) (_ BitVec 4))) #x0)
                (store ((as const (Array (_ BitVec 4) (_ BitVec 4))) #x0) i #x0)))
            (check-sat)
            """
        var b6 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: eqConstStore, budget: &b6) == [.unsat])

        // 7. eq-two-fresh-same-select-still-can-differ -> sat
        let eqFreshSameSelectDiff = """
            (set-logic QF_ABV)
            (declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
            (declare-const b (Array (_ BitVec 4) (_ BitVec 4)))
            (declare-const k (_ BitVec 4))
            (assert (= (select a k) (select b k)))
            (assert (distinct a b))
            (check-sat)
            """
        var b7 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: eqFreshSameSelectDiff, budget: &b7) == [.sat])

        // 8. 1-bit index domain exhaustion: if a and b agree on both #b0 and #b1, then a = b!
        let eqSmallDomain = """
            (set-logic QF_ABV)
            (declare-const a (Array (_ BitVec 1) (_ BitVec 4)))
            (declare-const b (Array (_ BitVec 1) (_ BitVec 4)))
            (assert (= (select a #b0) (select b #b0)))
            (assert (= (select a #b1) (select b #b1)))
            (assert (distinct a b))
            (check-sat)
            """
        var b8 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: eqSmallDomain, budget: &b8) == [.unsat])

        // 9. Report #6: positive equality between const-array + store and different const-array
        let eqConstStoreDiff = """
            (set-logic QF_ABV)
            (declare-const v3 (_ BitVec 2))
            (assert (= (store ((as const (Array (_ BitVec 3) (_ BitVec 2))) #b11) #b001 v3)
                       ((as const (Array (_ BitVec 3) (_ BitVec 2))) #b00)))
            (check-sat)
            """
        var b9 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.run(source: eqConstStoreDiff, budget: &b9) == [.unsat])
        var b9c = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(try SMTSolver.checkCertified(source: eqConstStoreDiff, budget: &b9c).result == .unsat)
    }

    @Test("H1: checkCertified and checkModel reject scripts without (check-sat) instead of defaulting to UNSAT")
    func h1EmptyScriptCheckCertifiedAndModel() throws {
        let noCheckSat = "(set-logic QF_BV) (declare-const x (_ BitVec 8))"
        var b1 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        #expect(throws: SATError.self) {
            _ = try SMTSolver.checkCertified(source: noCheckSat, budget: &b1)
        }
        var b2 = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        let parsed = try SMTLibParser.parse(noCheckSat, budget: &b2)
        #expect(throws: SATError.self) {
            _ = try SMTSolver.checkModel(script: parsed, budget: &b2)
        }
    }

    @Test("H2 & note n2: RUPChecker handles duplicate literals in clauses and certifies 64-bit signed arithmetic VCs")
    func h2RUPCheckerDuplicatesAndCertifiedOverflow() throws {
        // Direct unit test: duplicate literal in an original clause (e.g. from Tseitin `x & x`)
        let x = SATLiteral(variable: 0, isNegated: false)
        let y = SATLiteral(variable: 1, isNegated: false)
        let origWithDups: [[SATLiteral]] = [
            [x, x],
            [x.negated, y],
            [y.negated, y.negated]
        ]
        #expect(RUPChecker.verify(originalClauses: origWithDups, proof: [[]]))

        // Tautological clause in original clauses must be ignored cleanly
        let origWithTaut: [[SATLiteral]] = [
            [x, x.negated],
            [y],
            [y.negated]
        ]
        #expect(RUPChecker.verify(originalClauses: origWithTaut, proof: [[]]))

        // Bogus RUP proof step must STILL be rejected!
        let satClauses: [[SATLiteral]] = [[x, y], [x.negated, y.negated]]
        #expect(!RUPChecker.verify(originalClauses: satClauses, proof: [[x], []]))

        // Report #5: bare literals/numerals rejected as binders/declarations, and (g) rejected
        let report5Reject: [(String, String)] = [
            (
                "bare true param",
                "(set-logic QF_BV) (define-fun f ((true Bool)) Bool (not true)) (assert (f false)) (check-sat)"
            ),
            ("bare true let", "(set-logic QF_BV) (assert (let ((true false)) true)) (check-sat)"),
            ("bare hex decl", "(set-logic QF_BV) (declare-const #x01 (_ BitVec 8)) (assert (= #x01 #x02)) (check-sat)"),
            ("bare hex let", "(set-logic QF_BV) (assert (let ((#x01 #x02)) (= #x01 #x02))) (check-sat)"),
            ("bare numeral decl", "(set-logic QF_BV) (declare-const 42 (_ BitVec 8)) (assert (= 42 #x00)) (check-sat)"),
            ("zero-arg apply", "(set-logic QF_BV) (define-fun g () Bool true) (assert (g)) (check-sat)")
        ]
        for (label, script) in report5Reject {
            var b = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
            #expect(throws: SATError.self, "Expected rejection for \(label)") {
                _ = try SMTSolver.run(source: script, budget: &b)
            }
        }

        // 64-bit signed-add overflow VC (exact pattern from note n2 /tmp/rej/signed_add_no_overflow)
        let signedAddVC = """
            (set-logic QF_BV)
            (declare-const a (_ BitVec 64))
            (declare-const b (_ BitVec 64))
            (assert (bvsge a #x0000000000000000))
            (assert (bvsle a #x00000000000000ff))
            (assert (bvsge b #x0000000000000000))
            (assert (bvsle b #x00000000000000ff))
            (assert (not (and
                (bvsge (bvadd ((_ sign_extend 1) a) ((_ sign_extend 1) b)) ((_ sign_extend 1) #x8000000000000000))
                (bvsle (bvadd ((_ sign_extend 1) a) ((_ sign_extend 1) b)) ((_ sign_extend 1) #x7fffffffffffffff)))))
            (check-sat)
            """
        var b = Budget(maxSteps: 50_000_000, maxNodes: 5_000_000)
        let cert = try SMTSolver.checkCertified(source: signedAddVC, budget: &b)
        #expect(cert.result == .unsat)
        #expect(cert.certificate?.verifiedByRUP == true)
    }
}
