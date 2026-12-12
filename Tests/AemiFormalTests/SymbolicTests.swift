import FormalSupport
import Symbolic
import TLACore
import Testing

@Suite struct SymbolicTests {
    private static func parse(_ source: String) throws -> TLAModule {
        var budget = Budget(maxSteps: 500_000, maxStates: 50_000)
        return try TLAParser.parse(source, budget: &budget)
    }

    @Test func bmcFindsCounterexampleOnCounter() throws {
        let mod = try Self.parse(
            """
            ---- MODULE CounterBug ----
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Inv == x < 3
            ====
            """
        )
        var budget = Budget(maxSteps: 2_000_000, maxStates: 50_000)
        let res = try SymbolicChecker.checkBMC(
            module: mod,
            config: SymbolicConfig(bitWidth: 8, maxDepth: 6),
            budget: &budget
        )
        guard case .counterexample(let trace, let depth) = res else {
            Issue.record("expected counterexample, got \(res)")
            return
        }
        #expect(depth == 3)
        #expect(trace.count == 4)
        #expect(trace[0]["x"] == .int(0))
        #expect(trace[1]["x"] == .int(1))
        #expect(trace[2]["x"] == .int(2))
        #expect(trace[3]["x"] == .int(3))
    }

    @Test func bmcBoundedSafeOnClampedCounter() throws {
        let mod = try Self.parse(
            """
            ---- MODULE SafeCounter ----
            VARIABLE x
            Init == x = 0
            Next == IF x < 5 THEN x' = x + 1 ELSE x' = x
            Inv == x >= 0 /\\ x <= 5
            ====
            """
        )
        var budget = Budget(maxSteps: 4_000_000, maxStates: 50_000)
        let res = try SymbolicChecker.checkBMC(
            module: mod,
            config: SymbolicConfig(bitWidth: 8, maxDepth: 6),
            budget: &budget
        )
        #expect(res == .boundedSafe(depth: 6))
    }

    @Test func inductiveProvesBoundedCounterUnboundedly() throws {
        let mod = try Self.parse(
            """
            ---- MODULE InductiveCounter ----
            VARIABLE x
            Init == x = 0
            Next == IF x < 10 THEN x' = x + 1 ELSE x' = 0
            Inv == x >= 0 /\\ x <= 10
            ====
            """
        )
        var budget = Budget(maxSteps: 2_000_000, maxStates: 50_000)
        let res = try SymbolicChecker.checkInductive(
            module: mod,
            config: SymbolicConfig(bitWidth: 8),
            budget: &budget
        )
        #expect(res == .proved(method: .inductive, depth: 1, lemmas: 0))
    }

    @Test func kInductionProvesTwoStepDelayInvariant() throws {
        // Two-stage boolean pipeline: a starts FALSE, b starts FALSE; b' = a, a' = FALSE.
        // Inv == ~b is NOT 1-step inductive (arbitrary state with a=TRUE, b=FALSE steps to b'=TRUE),
        // but IS 2-step inductive because after 1 step a is always FALSE!
        let mod = try Self.parse(
            """
            ---- MODULE TwoStepPipe ----
            VARIABLES a, b
            Init == a = FALSE /\\ b = FALSE
            Next == a' = FALSE /\\ b' = a
            Inv == ~b
            ====
            """
        )
        var budget = Budget(maxSteps: 2_000_000, maxStates: 50_000)
        let oneStep = try SymbolicChecker.checkInductive(
            module: mod,
            config: SymbolicConfig(bitWidth: 8),
            budget: &budget
        )
        if case .inconclusive = oneStep {
            // Expected: Inv is not 1-step inductive.
        } else {
            Issue.record("expected 1-step induction inconclusive, got \(oneStep)")
        }

        let kRes = try SymbolicChecker.checkKInduction(
            module: mod,
            config: SymbolicConfig(bitWidth: 8, maxDepth: 4),
            budget: &budget
        )
        #expect(kRes == .proved(method: .kInduction, depth: 2, lemmas: 0))
    }

    @Test func ic3LearnsLemmaAndProvesNonInductiveInvariant() throws {
        // Classic non-inductive invariant:
        // Init: flag = FALSE /\ err = FALSE
        // Next: (flag = FALSE /\ flag' = FALSE /\ err' = FALSE) \/ (flag = TRUE /\ flag' = TRUE /\ err' = TRUE)
        // Inv: ~err. Not 1-step inductive (and not k-inductive without simple paths!),
        // because (flag=TRUE, err=FALSE) -> (flag=TRUE, err=TRUE) violates Inv.
        // IC3 discovers the strengthening lemma ~(flag = TRUE) and proves Inv unboundedly!
        let mod = try Self.parse(
            """
            ---- MODULE IC3Lemma ----
            VARIABLES flag, err
            Init == flag = FALSE /\\ err = FALSE
            Next ==
                \\/ (flag = FALSE /\\ flag' = FALSE /\\ err' = FALSE)
                \\/ (flag = TRUE /\\ flag' = TRUE /\\ err' = TRUE)
            Inv == ~err
            ====
            """
        )
        var budget = Budget(maxSteps: 2_000_000, maxStates: 50_000)
        let res = try SymbolicChecker.checkIC3(
            module: mod,
            config: SymbolicConfig(bitWidth: 4, maxDepth: 6),
            budget: &budget
        )
        guard case .proved(let method, _, let lemmas) = res else {
            Issue.record("expected IC3 proof, got \(res)")
            return
        }
        #expect(method == .ic3)
        #expect(lemmas >= 1)
    }

    @Test func ic3FindsGenuineMultiStepCounterexample() throws {
        let mod = try Self.parse(
            """
            ---- MODULE IC3Bug ----
            VARIABLES a, b
            Init == a = FALSE /\\ b = FALSE
            Next == a' = TRUE /\\ b' = a
            Inv == ~b
            ====
            """
        )
        var budget = Budget(maxSteps: 2_000_000, maxStates: 50_000)
        let res = try SymbolicChecker.checkIC3(
            module: mod,
            config: SymbolicConfig(bitWidth: 4, maxDepth: 6),
            budget: &budget
        )
        guard case .counterexample(let trace, let depth) = res else {
            Issue.record("expected counterexample, got \(res)")
            return
        }
        #expect(depth == 2)
        #expect(trace.count == 3)
        #expect(trace[0]["a"] == .bool(false))
        #expect(trace[0]["b"] == .bool(false))
        #expect(trace[2]["b"] == .bool(true))
    }

    @Test func bmcSolvesDieHardWaterJug() throws {
        // Classic TLA+ DieHard puzzle: find a trace reaching big = 4 using 3- and 5-gallon jugs.
        // Assert invariant big # 4 so BMC returns the shortest 6-step solution trace!
        let mod = try Self.parse(
            """
            ---- MODULE DieHard ----
            VARIABLES small, big
            Init == small = 0 /\\ big = 0
            FillSmall == small' = 3 /\\ UNCHANGED big
            FillBig == big' = 5 /\\ UNCHANGED small
            EmptySmall == small' = 0 /\\ UNCHANGED big
            EmptyBig == big' = 0 /\\ UNCHANGED small
            SmallToBig ==
                IF small + big <= 5
                THEN big' = small + big /\\ small' = 0
                ELSE big' = 5 /\\ small' = small - (5 - big)
            BigToSmall ==
                IF small + big <= 3
                THEN small' = small + big /\\ big' = 0
                ELSE small' = 3 /\\ big' = big - (3 - small)
            Next == FillSmall \\/ FillBig \\/ EmptySmall \\/ EmptyBig \\/ SmallToBig \\/ BigToSmall
            NotSolved == big # 4
            ====
            """
        )
        var budget = Budget(maxSteps: 10_000_000, maxStates: 100_000)
        let res = try SymbolicChecker.checkBMC(
            module: mod,
            config: SymbolicConfig(invariantName: "NotSolved", bitWidth: 6, maxDepth: 8),
            budget: &budget
        )
        guard case .counterexample(let trace, let depth) = res else {
            Issue.record("expected DieHard solution counterexample, got \(res)")
            return
        }
        #expect(depth == 6)
        #expect(trace.first?["small"] == .int(0))
        #expect(trace.first?["big"] == .int(0))
        #expect(trace.last?["big"] == .int(4))
    }

    @Test func inductiveCostIndependentOfStateSpaceSize() throws {
        // 32-bit counter up to 1,000,000,000: impossible for explicit-state BFS,
        // proved instantaneously in 1 SMT step by SymbolicChecker.checkInductive.
        let mod = try Self.parse(
            """
            ---- MODULE HugeCounter ----
            VARIABLE n
            Init == n = 0
            Next == IF n < 1000000000 THEN n' = n + 1 ELSE n' = 0
            Inv == n >= 0 /\\ n <= 1000000000
            ====
            """
        )
        var budget = Budget(maxSteps: 5_000_000, maxStates: 100_000)
        let res = try SymbolicChecker.checkInductive(
            module: mod,
            config: SymbolicConfig(bitWidth: 32),
            budget: &budget
        )
        #expect(res == .proved(method: .inductive, depth: 1, lemmas: 0))
    }
}
