import FormalSAT
import FormalSupport
import LeanKernel
import TLACore
import TLAPS
import TLC
import Testing

@Suite("Word-Level SMT Rewriting, CHOOSE, Parallel Frontier BFS, Parallel TLAPS & Dense Lean Tables")
struct CoverageAndRewriteTests {
    @Test("Word-level AC simplifier proves 64-bit bvmul/bvadd/bvxor identities instantaneously without bit-blasting")
    func wordLevelACSimplifierIdentities() throws {
        let smt = """
            (set-logic QF_BV)
            (declare-const a (_ BitVec 64))
            (declare-const b (_ BitVec 64))
            (declare-const c (_ BitVec 64))
            (assert (not (and
              (= (bvmul (bvmul a b) c) (bvmul c (bvmul b a)))
              (= (bvadd (bvadd a b) c) (bvadd a (bvadd b c)))
              (= (bvxor (bvxor a b) a) b)
              (= (bvand a (_ bv0 64)) (_ bv0 64))
              (= (bvmul a (_ bv1 64)) a))))
            (check-sat)
            """
        var budget = Budget(maxSteps: 100_000)
        let res = try SMTSolver.runWithOutput(source: smt, budget: &budget)
        #expect(res.results == [.unsat])
    }

    @Test("Word-level simplifier preserves SAT models and simplifies McCarthy array read-over-write")
    func wordLevelSimplifierPreservesSATAndArrays() throws {
        let satSMT = """
            (set-logic QF_BV)
            (declare-const x (_ BitVec 16))
            (declare-const y (_ BitVec 16))
            (assert (= (bvadd x (_ bv3 16)) (bvadd (_ bv3 16) y)))
            (assert (= x (_ bv42 16)))
            (check-sat)
            (get-value (x y))
            """
        var b1 = Budget(maxSteps: 1_000_000)
        let satOut = try SMTSolver.runWithOutput(source: satSMT, budget: &b1)
        #expect(satOut.results == [.sat])
        #expect(satOut.output.contains("(x #x002a)"))
        #expect(satOut.output.contains("(y #x002a)"))

        let arrSMT = """
            (set-logic QF_ABV)
            (declare-const a (Array (_ BitVec 16) (_ BitVec 16)))
            (declare-const v (_ BitVec 16))
            (assert (not (= (select (store (store a (_ bv1 16) v) (_ bv2 16) (_ bv9 16)) (_ bv1 16)) v)))
            (check-sat)
            """
        var b2 = Budget(maxSteps: 100_000)
        let arrOut = try SMTSolver.runWithOutput(source: arrSMT, budget: &b2)
        #expect(arrOut.results == [.unsat])
    }

    @Test("CHOOSE x \\in S : P(x) parses, evaluates identically in TLAEvaluator & TLABytecodeVM, and works in TLC")
    func chooseOperatorEndToEnd() throws {
        let spec = #"""
            ---- MODULE ChooseSpec ----
            EXTENDS Integers
            VARIABLES x
            MinEven(S) == CHOOSE n \in S : (n % 2 = 0) /\ (\A m \in S : (m % 2 = 0) => n <= m)
            Init == x = MinEven({3, 4, 2, 7, 6})
            Next == IF x < 6 THEN x' = CHOOSE k \in {1, 2, 3, 4, 5, 6} : k > x ELSE UNCHANGED x
            Safe == x >= 2 /\ x <= 6
            ====
            """#
        var budget = Budget(maxSteps: 1_000_000)
        let mod = try TLAParser.parse(spec, budget: &budget)
        let body = try #require(mod.definitions["MinEven"]?.body)

        var v1 = TLAEvaluator(module: mod, budget: Budget(maxSteps: 1_000_000))
        let resV1 = try v1.eval(
            body,
            state: [:],
            bindings: ["S": .makeSet([.int(3), .int(4), .int(2), .int(7), .int(6)])]
        )
        #expect(resV1 == .int(2))

        // Bytecode VM equivalence on a closed CHOOSE expression:
        let initBody = try #require(mod.definitions["Init"]?.body)
        let prog = try TLABytecodeCompiler.compile(exprID: initBody, in: mod, budget: &budget)
        var vm = TLABytecodeVM(module: mod, budget: Budget(maxSteps: 1_000_000))
        #expect(try vm.evaluate(prog, state: ["x": .int(2)]) == .bool(true))
        #expect(try vm.evaluate(prog, state: ["x": .int(4)]) == .bool(false))

        let checkRes = try TLCChecker.check(
            module: mod,
            config: TLAConfig(initName: "Init", nextName: "Next", invariants: ["Safe"], checkDeadlock: false),
            budget: &budget
        )
        #expect(checkRes.verdict == .ok)
        #expect(checkRes.distinctStates == 5)  // x in 2..6
    }

    @Test("TLCChecker.checkFrontierOnlyParallel matches sequential counts across 4 workers")
    func parallelFrontierOnlyBFS() async throws {
        let spec = #"""
            ---- MODULE FrontierPar ----
            VARIABLES a, b, c
            Init == a = 0 /\ b = 0 /\ c = 0
            StepA == a < 4 /\ a' = a + 1 /\ UNCHANGED << b, c >>
            StepB == b < 4 /\ b' = b + 1 /\ UNCHANGED << a, c >>
            StepC == c < 4 /\ c' = c + 1 /\ UNCHANGED << a, b >>
            Next == StepA \/ StepB \/ StepC
            Safe == a <= 4 /\ b <= 4 /\ c <= 4
            ====
            """#
        var b1 = Budget(maxSteps: 2_000_000)
        let mod = try TLAParser.parse(spec, budget: &b1)
        let cfg = TLAConfig(initName: "Init", nextName: "Next", invariants: ["Safe"], checkDeadlock: false)
        let seq = try TLCChecker.checkFrontierOnly(module: mod, config: cfg, budget: &b1)
        var b2 = Budget(maxSteps: 2_000_000)
        let par = try await TLCChecker.checkFrontierOnlyParallel(module: mod, config: cfg, workers: 4, budget: &b2)
        #expect(par.verdict == .ok)
        #expect(par.distinctStates == seq.distinctStates)
        #expect(par.distinctStates == 125)
        #expect(par.transitionsChecked == seq.transitionsChecked)
        #expect(par.diameter == seq.diameter)
    }

    @Test("TLAPSChecker.checkParallel discharges multiple structured theorems deterministically in parallel")
    func parallelTLAPSDischarge() async throws {
        let src = #"""
            ---- MODULE ParallelTLAPS ----
            VARIABLES x, y
            Init == x = 0 /\ y = 0
            Step == x < 10 /\ x' = x + 1 /\ y' = y + 1
            Safe == x >= 0 /\ x <= 10 /\ y = x

            THEOREM T1 == (Init => Safe) /\ ((Safe /\ Step) => (x' >= 0 /\ x' <= 10 /\ y' = x'))
            PROOF
              <1>1. Init => Safe BY DEF Init, Safe
              <1>2. (Safe /\ Step) => (x' >= 0 /\ x' <= 10 /\ y' = x') BY DEF Safe, Step
              <1>3. QED BY <1>1, <1>2

            THEOREM T2 == Init => (x + y = 0)
            PROOF
              <1>1. Init => (x + y = 0) BY DEF Init
              <1>2. QED BY <1>1
            ====
            """#
        var b1 = Budget(maxSteps: 5_000_000)
        let seq = try TLAPSChecker.check(source: src, bitWidth: 8, budget: &b1)
        var b2 = Budget(maxSteps: 5_000_000)
        let par = try await TLAPSChecker.checkParallel(source: src, bitWidth: 8, workers: 4, budget: &b2)
        #expect(par == seq)
        #expect(par.allProved)
        #expect(par.provedCount == 5)
    }
}
