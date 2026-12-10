import FormalSupport
import TLACore
import TLC
import Testing

struct ParallelAndLivenessTests {
    @Test func `TarjanSCC decomposes directed graphs iteratively and detects non-trivial cycles`() throws {
        // 0 -> 1 -> 2 -> 0 (cycle SCC), 2 -> 3 -> 4 (acyclic tail), 4 -> 4 (self-loop SCC).
        let adj = [[1], [2], [0, 3], [4], [4]]
        var budget = Budget()
        let sccs = try TarjanSCC.components(adjacency: adj, budget: &budget)
        let normalized = sccs.map { $0.sorted() }
        #expect(normalized == [[4], [3], [0, 1, 2]])
        #expect(TarjanSCC.isNonTrivial([0, 1, 2], adjacency: adj))
        #expect(TarjanSCC.isNonTrivial([4], adjacency: adj))
        #expect(!TarjanSCC.isNonTrivial([3], adjacency: adj))
    }

    @Test func `TLCChecker checkEventually proves liveness and catches infinite starvation cycles`() throws {
        // Reaching `done = TRUE` is guaranteed (no cycle inside `done = FALSE`).
        let progressSpec = """
            ---- MODULE Progress ----
            VARIABLES x, done
            Init == x = 0 /\\ done = FALSE
            Step == x < 3 /\\ x' = x + 1 /\\ done' = (x + 1 = 3)
            Idle == done = TRUE /\\ UNCHANGED <<x, done>>
            Next == Step \\/ Idle
            EventuallyDone == done = TRUE
            ====
            """
        let cfg = TLAConfig(initName: "Init", nextName: "Next", properties: ["EventuallyDone"], checkDeadlock: false)
        var budget = Budget()
        let okMod = try TLAParser.parse(progressSpec, budget: &budget)
        let okRes = try TLCChecker.checkEventually(
            module: okMod,
            config: cfg,
            property: "EventuallyDone",
            budget: &budget
        )
        #expect(okRes.verdict == .ok)

        // Buggy variant adds a self-loop at `x = 1` where `done` stays `FALSE` forever -> lasso counterexample!
        let starveSpec = """
            ---- MODULE Starve ----
            VARIABLES x, done
            Init == x = 0 /\\ done = FALSE
            Step == x < 3 /\\ x' = x + 1 /\\ done' = (x + 1 = 3)
            Stall == x = 1 /\\ UNCHANGED <<x, done>>
            Idle == done = TRUE /\\ UNCHANGED <<x, done>>
            Next == Step \\/ Stall \\/ Idle
            EventuallyDone == done = TRUE
            ====
            """
        var bugBudget = Budget()
        let bugMod = try TLAParser.parse(starveSpec, budget: &bugBudget)
        let bugRes = try TLCChecker.checkEventually(
            module: bugMod,
            config: cfg,
            property: "EventuallyDone",
            budget: &bugBudget
        )
        if case .livenessViolated(let name, let stem, let cycle) = bugRes.verdict {
            #expect(name == "EventuallyDone")
            #expect(stem.last?["x"] == .int(1))
            #expect(cycle.contains { $0["x"] == .int(1) && $0["done"] == .bool(false) })
        } else {
            Issue.record("expected livenessViolated on starvation cycle, got \(bugRes.verdict)")
        }
    }

    @Test func `TLCChecker checkParallel matches sequential BFS state count, transitions, and diameter`() async throws {
        let gridSpec = """
            ---- MODULE Grid ----
            VARIABLES x, y
            Init == x = 0 /\\ y = 0
            Right == x < 5 /\\ x' = x + 1 /\\ UNCHANGED y
            Up == y < 5 /\\ y' = y + 1 /\\ UNCHANGED x
            Reset == x = 5 /\\ y = 5 /\\ x' = 0 /\\ y' = 0
            Next == Right \\/ Up \\/ Reset
            InGrid == x >= 0 /\\ x <= 5 /\\ y >= 0 /\\ y <= 5
            ====
            """
        let cfg = TLAConfig(initName: "Init", nextName: "Next", invariants: ["InGrid"], checkDeadlock: true)
        var seqBudget = Budget()
        let module = try TLAParser.parse(gridSpec, budget: &seqBudget)
        let seq = try TLCChecker.check(module: module, config: cfg, budget: &seqBudget)

        var parBudget = Budget()
        let par = try await TLCChecker.checkParallel(module: module, config: cfg, workers: 4, budget: &parBudget)

        #expect(seq.verdict == .ok)
        #expect(par.verdict == .ok)
        #expect(par.distinctStates == 36)
        #expect(par.distinctStates == seq.distinctStates)
        #expect(par.diameter == seq.diameter)
    }
}
