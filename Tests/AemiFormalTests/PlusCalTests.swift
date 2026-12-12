import FormalSupport
import PlusCal
import TLACore
import TLC
import Testing

@Suite struct PlusCalTests {
    @Test func cSyntaxCounterRoundTripsThroughTLC() throws {
        let source = """
            ---- MODULE Counter ----
            EXTENDS Integers, TLC
            (* --algorithm Counter {
                variables x = 0;
                {
                    Loop: while (x < 4) {
                        x := x + 1;
                    };
                }
            } *)
            InRange == x >= 0 /\\ x <= 4
            ====
            """
        var budget = Budget(maxSteps: 1_000_000, maxStates: 50_000)
        let module = try PlusCalTranslator.translateToModule(source, budget: &budget)
        let res = try TLCChecker.check(
            module: module,
            config: TLAConfig(initName: "Init", nextName: "Next", invariants: ["InRange"]),
            budget: &budget
        )
        #expect(res.verdict == .ok)
        #expect(res.distinctStates >= 5)
    }

    @Test func pSyntaxEitherAndWithNondeterminism() throws {
        let source = """
            ---- MODULE Nondet ----
            EXTENDS Integers, TLC
            (* --algorithm Nondet
            variables x = 0;
            begin
                Step:
                    either
                        with v \\in 1..3 do
                            x := x + v;
                        end with;
                    or
                        x := 10;
                    end either;
            end algorithm; *)
            ValidX == x \\in {0, 1, 2, 3, 10}
            ====
            """
        var budget = Budget(maxSteps: 1_000_000, maxStates: 50_000)
        let module = try PlusCalTranslator.translateToModule(source, budget: &budget)
        let res = try TLCChecker.check(
            module: module,
            config: TLAConfig(initName: "Init", nextName: "Next", invariants: ["ValidX"]),
            budget: &budget
        )
        #expect(res.verdict == .ok)
        #expect(res.distinctStates == 5)
    }

    @Test func multiProcessMutexWithAwaitVerifiedByTLC() throws {
        let source = """
            ---- MODULE Mutex ----
            EXTENDS Integers, TLC
            (* --algorithm Mutex {
                variables lock = FALSE;
                process (p \\in {1, 2}) {
                    Acquire:
                        await lock = FALSE;
                        lock := TRUE;
                    Critical:
                        skip;
                    Release:
                        lock := FALSE;
                        goto Acquire;
                }
            } *)
            MutualExclusion == ~(pc[1] = "Critical" /\\ pc[2] = "Critical")
            ====
            """
        var budget = Budget(maxSteps: 2_000_000, maxStates: 50_000)
        let module = try PlusCalTranslator.translateToModule(source, budget: &budget)
        let res = try TLCChecker.check(
            module: module,
            config: TLAConfig(initName: "Init", nextName: "Next", invariants: ["MutualExclusion"]),
            budget: &budget
        )
        #expect(res.verdict == .ok)
        #expect(res.distinctStates >= 4)
    }

    @Test func multiProcessBrokenLockCaughtByTLC() throws {
        let source = """
            ---- MODULE BrokenMutex ----
            EXTENDS Integers, TLC
            (* --algorithm BrokenMutex {
                variables lock = FALSE;
                process (p \\in {1, 2}) {
                    Check:
                        await lock = FALSE;
                    SetLock:
                        lock := TRUE;
                    Critical:
                        skip;
                    Release:
                        lock := FALSE;
                }
            } *)
            MutualExclusion == ~(pc[1] = "Critical" /\\ pc[2] = "Critical")
            ====
            """
        var budget = Budget(maxSteps: 2_000_000, maxStates: 50_000)
        let module = try PlusCalTranslator.translateToModule(source, budget: &budget)
        let res = try TLCChecker.check(
            module: module,
            config: TLAConfig(initName: "Init", nextName: "Next", invariants: ["MutualExclusion"]),
            budget: &budget
        )
        guard case .invariantViolated(let inv, let trace) = res.verdict else {
            Issue.record("expected MutualExclusion violation, got \(res.verdict)")
            return
        }
        #expect(inv == "MutualExclusion")
        #expect(trace.count >= 4)
    }
}
