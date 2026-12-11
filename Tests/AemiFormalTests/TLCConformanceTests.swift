import FormalSupport
import TLACore
import TLC
import Testing

@Suite("TLC Differential Conformance & Standard Modules (Roadmaps 0014, 0017, 0019, 0043)")
struct TLCConformanceTests {
    @Test("DieHard 3/5-gallon jugs matches Java TLC reference (shortest 7-state trace to big = 4)")
    func dieHardReferenceTrace() throws {
        let spec = """
            ---- MODULE DieHard ----
            EXTENDS Naturals
            VARIABLES small, big
            Init == small = 0 /\\ big = 0
            FillSmall == small' = 3 /\\ big' = big
            FillBig == big' = 5 /\\ small' = small
            EmptySmall == small' = 0 /\\ big' = big
            EmptyBig == big' = 0 /\\ small' = small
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
        var budget = Budget(maxSteps: 1_000_000)
        let mod = try TLAParser.parse(spec, budget: &budget)
        let cfg = try TLAConfig.parse("INIT Init\nNEXT Next\nINVARIANT NotSolved\n", budget: &budget)
        let result = try TLCChecker.check(module: mod, config: cfg, budget: &budget)
        guard case .invariantViolated(let inv, let trace) = result.verdict else {
            Issue.record("expected NotSolved invariant violation, got \(result.verdict)")
            return
        }
        #expect(inv == "NotSolved")
        // Java TLC BFS finds the exact 7-state shortest solution: (0,0)->(0,5)->(3,2)->(0,2)->(2,0)->(2,5)->(3,4)
        #expect(trace.count == 7)
        #expect(trace.last?["big"] == .int(4))
        #expect(result.renderTLA().contains("Invariant NotSolved is violated."))
        #expect(result.renderJSON().contains("\"verdict\":\"invariantViolated\""))
        #expect(result.renderJSON().contains("\"trace\":["))
    }

    @Test("Two-Phase Commit safe spec passes and buggy spec violates TCConsistent")
    func twoPhaseCommitConformance() throws {
        let spec = """
            ---- MODULE TwoPhase ----
            EXTENDS Naturals
            VARIABLES rm1, rm2, tm
            Init == rm1 = "working" /\\ rm2 = "working" /\\ tm = "init"
            Prepare1 == rm1 = "working" /\\ rm1' = "prepared" /\\ UNCHANGED <<rm2, tm>>
            Prepare2 == rm2 = "working" /\\ rm2' = "prepared" /\\ UNCHANGED <<rm1, tm>>
            TMCommit == tm = "init" /\\ rm1 = "prepared" /\\ rm2 = "prepared" /\\ tm' = "committed" /\\ UNCHANGED <<rm1, rm2>>
            TMCommitBuggy == tm = "init" /\\ rm1 = "prepared" /\\ tm' = "committed" /\\ UNCHANGED <<rm1, rm2>>
            TMAbort == tm = "init" /\\ tm' = "aborted" /\\ UNCHANGED <<rm1, rm2>>
            RM1Commit == tm = "committed" /\\ rm1' = "committed" /\\ UNCHANGED <<rm2, tm>>
            RM2Commit == tm = "committed" /\\ rm2' = "committed" /\\ UNCHANGED <<rm1, tm>>
            RM1Abort == (tm = "aborted" \\/ rm1 = "working") /\\ rm1' = "aborted" /\\ UNCHANGED <<rm2, tm>>
            RM2Abort == (tm = "aborted" \\/ rm2 = "working") /\\ rm2' = "aborted" /\\ UNCHANGED <<rm1, tm>>
            Stutter == UNCHANGED <<rm1, rm2, tm>>
            NextSafe == Prepare1 \\/ Prepare2 \\/ TMCommit \\/ TMAbort \\/ RM1Commit \\/ RM2Commit \\/ RM1Abort \\/ RM2Abort \\/ Stutter
            NextBuggy == Prepare1 \\/ Prepare2 \\/ TMCommitBuggy \\/ TMAbort \\/ RM1Commit \\/ RM2Commit \\/ RM1Abort \\/ RM2Abort \\/ Stutter
            TCConsistent == ~(rm1 = "committed" /\\ rm2 = "aborted") /\\ ~(rm2 = "committed" /\\ rm1 = "aborted")
            ====
            """
        var budget = Budget(maxSteps: 1_000_000)
        let mod = try TLAParser.parse(spec, budget: &budget)
        let safeCfg = try TLAConfig.parse("INIT Init\nNEXT NextSafe\nINVARIANT TCConsistent\n", budget: &budget)
        let safeRes = try TLCChecker.check(module: mod, config: safeCfg, budget: &budget)
        #expect(safeRes.verdict == .ok)
        #expect(safeRes.distinctStates > 10)

        let buggyCfg = try TLAConfig.parse("INIT Init\nNEXT NextBuggy\nINVARIANT TCConsistent\n", budget: &budget)
        let buggyRes = try TLCChecker.check(module: mod, config: buggyCfg, budget: &budget)
        if case .invariantViolated(let name, let trace) = buggyRes.verdict {
            #expect(name == "TCConsistent")
            #expect(trace.count >= 4)
        } else {
            Issue.record("expected buggy 2PC to violate TCConsistent, got \(buggyRes.verdict)")
        }
    }

    @Test("CONSTRAINT bounds infinite counter and VIEW collapses equivalence classes")
    func constraintAndViewDirectives() throws {
        let spec = """
            ---- MODULE BoundedCounter ----
            EXTENDS Naturals
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Bound == x <= 5
            Mod3 == x % 3
            Inv == x <= 5
            ====
            """
        var budget = Budget(maxSteps: 100_000)
        let mod = try TLAParser.parse(spec, budget: &budget)

        let cfgBound = try TLAConfig.parse(
            "INIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            budget: &budget
        )
        let resBound = try TLCChecker.check(module: mod, config: cfgBound, budget: &budget)
        #expect(resBound.verdict == .ok)
        #expect(resBound.distinctStates == 6)  // 0..5

        let cfgView = try TLAConfig.parse(
            "INIT Init\nNEXT Next\nVIEW Mod3\nCHECK_DEADLOCK FALSE\n",
            budget: &budget
        )
        let resView = try TLCChecker.check(module: mod, config: cfgView, budget: &budget)
        #expect(resView.verdict == .ok)
        #expect(resView.distinctStates == 3)  // 0, 1, 2 (mod 3)
    }

    @Test("FiniteSets, Bags, and TLC standard module builtins evaluate accurately")
    func standardModuleBuiltins() throws {
        let spec = """
            ---- MODULE StdBuiltins ----
            EXTENDS Naturals, FiniteSets, Bags, TLC
            VARIABLE ok
            S == {1, 2, 3}
            B == SetToBag(S)
            Init == ok = (IsFiniteSet(S) /\\ Cardinality(S) = 3 /\\ IsABag(B) /\\ BagToSet(B) = S /\\ BagCardinality(B) = 3 /\\ BagIn(2, B) /\\ CopiesIn(2, B) = 1 /\\ CopiesIn(9, B) = 0 /\\ Assert(TRUE, "ok") /\\ ToString(42) = "42")
            Next == ok' = ok
            Inv == ok = TRUE
            ====
            """
        var budget = Budget(maxSteps: 100_000)
        let mod = try TLAParser.parse(spec, budget: &budget)
        let cfg = try TLAConfig.parse("INIT Init\nNEXT Next\nINVARIANT Inv\n", budget: &budget)
        let res = try TLCChecker.check(module: mod, config: cfg, budget: &budget)
        #expect(res.verdict == .ok)
        #expect(res.distinctStates == 1)
    }
}
