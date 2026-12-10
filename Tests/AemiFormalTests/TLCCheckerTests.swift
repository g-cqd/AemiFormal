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

    @Test
    func `TLCChecker model-checks real CredentialRefresh protocol with functions, EXCEPT, and set comprehensions`()
        throws
    {
        let spec = """
            ---- MODULE CredentialRefresh ----
            EXTENDS Naturals, FiniteSets
            CONSTANTS Runs, MaxLogins, MaySaveFail
            VARIABLES stored, spent, next, lock, pc, cur, logins, fresh

            Init ==
                /\\ stored = 1
                /\\ spent = {}
                /\\ next = 2
                /\\ lock = "free"
                /\\ pc = [r \\in Runs |-> "start"]
                /\\ cur = [r \\in Runs |-> 0]
                /\\ logins = 1
                /\\ fresh = [r \\in Runs |-> 0]

            Lock(r) ==
                /\\ pc[r] = "start"
                /\\ stored # 0
                /\\ lock = "free"
                /\\ lock' = r
                /\\ pc' = [pc EXCEPT ![r] = "locked"]
                /\\ UNCHANGED <<stored, spent, next, cur, logins, fresh>>

            Reload(r) ==
                /\\ pc[r] = "locked"
                /\\ IF stored = 0
                    THEN /\\ pc' = [pc EXCEPT ![r] = "done"] /\\ lock' = "free" /\\ cur' = cur
                    ELSE /\\ pc' = [pc EXCEPT ![r] = "loaded"] /\\ cur' = [cur EXCEPT ![r] = stored] /\\ lock' = lock
                /\\ UNCHANGED <<stored, spent, next, logins, fresh>>

            Refresh(r) ==
                /\\ pc[r] = "loaded"
                /\\ IF cur[r] \\in spent
                    THEN /\\ pc' = [pc EXCEPT ![r] = "refused"] /\\ UNCHANGED <<spent, next, fresh>>
                    ELSE /\\ spent' = spent \\cup {cur[r]}
                         /\\ fresh' = [fresh EXCEPT ![r] = next]
                         /\\ next' = next + 1
                         /\\ pc' = [pc EXCEPT ![r] = "refreshed"]
                /\\ UNCHANGED <<stored, lock, cur, logins>>

            Save(r) ==
                /\\ pc[r] = "refreshed"
                /\\ IF stored = cur[r] THEN stored' = fresh[r] ELSE stored' = stored
                /\\ pc' = [pc EXCEPT ![r] = "saved"]
                /\\ UNCHANGED <<spent, next, lock, cur, logins, fresh>>

            SaveFails(r) ==
                /\\ MaySaveFail
                /\\ pc[r] = "refreshed"
                /\\ pc' = [pc EXCEPT ![r] = "storageError"]
                /\\ UNCHANGED <<stored, spent, next, lock, cur, logins, fresh>>

            Release(r) ==
                /\\ pc[r] \\in {"saved", "refused", "storageError"}
                /\\ lock = r
                /\\ lock' = "free"
                /\\ pc' = [pc EXCEPT ![r] = "done"]
                /\\ UNCHANGED <<stored, spent, next, cur, logins, fresh>>

            Logout ==
                /\\ stored # 0
                /\\ stored' = 0
                /\\ UNCHANGED <<spent, next, lock, pc, cur, logins, fresh>>

            Login ==
                /\\ logins < MaxLogins
                /\\ stored' = next
                /\\ next' = next + 1
                /\\ logins' = logins + 1
                /\\ UNCHANGED <<spent, lock, pc, cur, fresh>>

            Next ==
                \\/ \\E r \\in Runs : Lock(r) \\/ Reload(r) \\/ Refresh(r) \\/ Save(r) \\/ SaveFails(r) \\/ Release(r)
                \\/ Logout \\/ Login

            TypeOK ==
                /\\ lock \\in Runs \\cup {"free"}
                /\\ pc \\in [Runs -> {"start", "locked", "loaded", "refreshed", "saved", "refused", "storageError", "done"}]
                /\\ stored \\in 0..next
                /\\ spent \\subseteq 1..next

            StoredTokenUsable == (\\A r \\in Runs : pc[r] # "refreshed") => (stored # 0 => stored \\notin spent)
            OneRefresher == Cardinality({r \\in Runs : pc[r] \\in {"locked", "loaded", "refreshed", "saved", "refused", "storageError"}}) <= 1
            NoDoubleSpend == \\A r \\in Runs : pc[r] # "refused"
            ====
            """
        let safeCfg = """
            INIT Init
            NEXT Next
            CHECK_DEADLOCK FALSE
            CONSTANTS
                Runs = {r1, r2}
                MaxLogins = 2
                MaySaveFail = FALSE
            INVARIANTS
                TypeOK
                StoredTokenUsable
                OneRefresher
                NoDoubleSpend
            """
        var safeBudget = Budget(maxSteps: 5_000_000, maxStates: 50_000)
        let module = try TLAParser.parse(spec, budget: &safeBudget)
        let cfg = try TLAConfig.parse(safeCfg, budget: &safeBudget)
        let safeResult = try TLCChecker.check(module: module, config: cfg, budget: &safeBudget)
        #expect(safeResult.verdict == .ok)
        #expect(safeResult.distinctStates > 100)

        // With `MaySaveFail = TRUE`, a dropped save leaves a spent token in storage -> violates `StoredTokenUsable`!
        let failCfg = safeCfg.replacing("MaySaveFail = FALSE", with: "MaySaveFail = TRUE")
        var failBudget = Budget(maxSteps: 5_000_000, maxStates: 50_000)
        let failResult = try TLCChecker.check(
            module: module,
            config: try TLAConfig.parse(failCfg, budget: &failBudget),
            budget: &failBudget
        )
        if case .invariantViolated(let name, let trace) = failResult.verdict {
            #expect(name == "StoredTokenUsable")
            #expect(trace.count >= 5)
        } else {
            Issue.record("expected StoredTokenUsable violation when MaySaveFail = TRUE, got \(failResult.verdict)")
        }
    }

    @Test
    func `TLCChecker verifies Sequences, LET, CASE, UNION, SUBSET, and UNCHANGED vars on bounded stack automaton`()
        throws
    {
        let spec = """
            ---- MODULE BoundedStack ----
            EXTENDS Naturals, Sequences, FiniteSets
            CONSTANTS MaxDepth
            VARIABLES input, pos, stack, status

            vars == <<input, pos, stack, status>>

            Init ==
                /\\ input \\in {<<1, 1, 2, 2>>, <<1, 2>>, <<1, 2, 2>>}
                /\\ pos = 0
                /\\ stack = <<>>
                /\\ status = "run"

            Step ==
                /\\ status = "run"
                /\\ pos < Len(input)
                /\\ LET tok == input[pos + 1] IN
                   CASE tok = 1 ->
                            IF Len(stack) < MaxDepth
                            THEN /\\ stack' = Append(stack, 1) /\\ pos' = pos + 1 /\\ status' = "run"
                            ELSE /\\ status' = "overflow" /\\ UNCHANGED <<pos, stack>>
                     [] tok = 2 ->
                            IF Len(stack) > 0
                            THEN /\\ stack' = SubSeq(stack, 1, Len(stack) - 1) /\\ pos' = pos + 1 /\\ status' = "run"
                            ELSE /\\ status' = "underflow" /\\ UNCHANGED <<pos, stack>>
                     [] OTHER ->
                            /\\ status' = "bad" /\\ UNCHANGED <<pos, stack>>
                /\\ UNCHANGED input

            Finish ==
                /\\ status = "run"
                /\\ pos = Len(input)
                /\\ status' = IF Len(stack) = 0 THEN "ok" ELSE "unclosed"
                /\\ UNCHANGED <<input, pos, stack>>

            Stutter ==
                /\\ status # "run"
                /\\ UNCHANGED vars

            Next == Step \\/ Finish \\/ Stutter

            DepthBound == Len(stack) <= MaxDepth
            ValidStatus == status \\in UNION {{"run", "ok"}, {"overflow", "underflow", "unclosed"}}
            PrefixConcatOK == (Len(stack) > 0) => (<<Head(stack)>> \\o Tail(stack) = stack)
            ====
            """
        let cfg = """
            INIT Init
            NEXT Next
            CONSTANT MaxDepth = 2
            INVARIANTS
                DepthBound
                ValidStatus
                PrefixConcatOK
            """
        var budget = Budget()
        let module = try TLAParser.parse(spec, budget: &budget)
        let config = try TLAConfig.parse(cfg, budget: &budget)
        let result = try TLCChecker.check(module: module, config: config, budget: &budget)
        #expect(result.verdict == .ok)
        #expect(result.distinctStates >= 10)
    }
}
