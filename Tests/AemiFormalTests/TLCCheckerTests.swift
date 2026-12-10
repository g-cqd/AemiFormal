import FormalSupport
import TLACore
import TLC
import Testing

struct TLCCheckerTests {
    private static let boundedCounterSpec = """
        ---- MODULE Counter ----
        EXTENDS Naturals
        CONSTANTS Max
        VARIABLES x

        Init == x = 0

        Inc == x < Max /\\ x' = x + 1
        Reset == x = Max /\\ x' = 0
        Next == Inc \\/ Reset

        TypeOK == x \\in 0..Max
        InBounds == x >= 0 /\\ x <= Max
        ====
        """

    private static let boundedCounterCfg = """
        INIT Init
        NEXT Next
        CONSTANT Max = 4
        INVARIANTS
            TypeOK
            InBounds
        """

    @Test func `TLCChecker verifies bounded counter model with exact reachable states and diameter`() throws {
        var budget = Budget()
        let module = try TLAParser.parse(Self.boundedCounterSpec, budget: &budget)
        let config = try TLAConfig.parse(Self.boundedCounterCfg, budget: &budget)
        let result = try TLCChecker.check(module: module, config: config, budget: &budget)

        #expect(result.verdict == .ok)
        #expect(result.distinctStates == 5)
        #expect(result.transitionsChecked == 5)
        #expect(result.diameter == 4)
    }

    @Test func `TLCChecker catches buggy counter without guard and returns shortest counterexample trace`() throws {
        let buggySpec = """
            ---- MODULE BuggyCounter ----
            VARIABLES x
            Init == x = 0
            Next == x' = x + 1
            InBounds == x <= 2
            ====
            """
        let cfg = """
            INIT Init
            NEXT Next
            INVARIANT InBounds
            """
        var budget = Budget()
        let module = try TLAParser.parse(buggySpec, budget: &budget)
        let config = try TLAConfig.parse(cfg, budget: &budget)
        let result = try TLCChecker.check(module: module, config: config, budget: &budget)

        if case .invariantViolated(let name, let trace) = result.verdict {
            #expect(name == "InBounds")
            #expect(trace.count == 4)
            #expect(trace.map { $0["x"] } == [.int(0), .int(1), .int(2), .int(3)])
        } else {
            Issue.record("expected invariantViolated, got \(result.verdict)")
        }
    }

    @Test func `TLCChecker verifies two-process mutual exclusion and rejects buggy lock`() throws {
        let mutexSpec = """
            ---- MODULE Mutex ----
            VARIABLES pc1, pc2, lock

            Init == pc1 = "idle" /\\ pc2 = "idle" /\\ lock = FALSE

            Enter1 == pc1 = "idle" /\\ lock = FALSE /\\ pc1' = "crit" /\\ lock' = TRUE /\\ UNCHANGED pc2
            Exit1  == pc1 = "crit" /\\ pc1' = "idle" /\\ lock' = FALSE /\\ UNCHANGED pc2
            Enter2 == pc2 = "idle" /\\ lock = FALSE /\\ pc2' = "crit" /\\ lock' = TRUE /\\ UNCHANGED pc1
            Exit2  == pc2 = "crit" /\\ pc2' = "idle" /\\ lock' = FALSE /\\ UNCHANGED pc1

            Next == Enter1 \\/ Exit1 \\/ Enter2 \\/ Exit2

            MutualExclusion == ~(pc1 = "crit" /\\ pc2 = "crit")
            ====
            """
        let cfg = """
            INIT Init
            NEXT Next
            INVARIANT MutualExclusion
            """
        var budget = Budget()
        let module = try TLAParser.parse(mutexSpec, budget: &budget)
        let config = try TLAConfig.parse(cfg, budget: &budget)
        let result = try TLCChecker.check(module: module, config: config, budget: &budget)

        #expect(result.verdict == .ok)
        #expect(result.distinctStates == 3)

        // Buggy variant: process 2 forgets to check `lock = FALSE`.
        let buggyMutex = mutexSpec.replacing(
            "Enter2 == pc2 = \"idle\" /\\ lock = FALSE /\\",
            with: "Enter2 == pc2 = \"idle\" /\\"
        )
        var bugBudget = Budget()
        let bugMod = try TLAParser.parse(buggyMutex, budget: &bugBudget)
        let bugResult = try TLCChecker.check(module: bugMod, config: config, budget: &bugBudget)
        if case .invariantViolated(let name, let trace) = bugResult.verdict {
            #expect(name == "MutualExclusion")
            #expect(trace.count == 3)
            #expect(trace.last?["pc1"] == .string("crit"))
            #expect(trace.last?["pc2"] == .string("crit"))
        } else {
            Issue.record("expected MutualExclusion violation on buggy lock")
        }
    }

    @Test func `TLCChecker detects deadlock and respects state budget bounds`() throws {
        let deadSpec = """
            ---- MODULE Dead ----
            VARIABLES x
            Init == x = 0
            Next == x = 0 /\\ x' = 1
            ====
            """
        let deadCfg = """
            INIT Init
            NEXT Next
            CHECK_DEADLOCK TRUE
            """
        var budget = Budget()
        let deadMod = try TLAParser.parse(deadSpec, budget: &budget)
        let deadConf = try TLAConfig.parse(deadCfg, budget: &budget)
        let deadRes = try TLCChecker.check(module: deadMod, config: deadConf, budget: &budget)
        if case .deadlock(let trace) = deadRes.verdict {
            #expect(trace.map { $0["x"] } == [.int(0), .int(1)])
        } else {
            Issue.record("expected deadlock verdict")
        }

        // Unbounded counter stopped cleanly by Budget.maxStates.
        let infSpec = """
            ---- MODULE Inf ----
            VARIABLES x
            Init == x = 0
            Next == x' = x + 1
            ====
            """
        var smallBudget = Budget(maxSteps: 1000, maxStates: 5)
        let infMod = try TLAParser.parse(infSpec, budget: &smallBudget)
        let infConf = TLAConfig(initName: "Init", nextName: "Next", invariants: [], checkDeadlock: false)
        #expect(throws: TLAError.limit(LimitError(kind: .states, limit: 5, operation: "TLCChecker.bfs"))) {
            _ = try TLCChecker.check(module: infMod, config: infConf, budget: &smallBudget)
        }
    }
}
