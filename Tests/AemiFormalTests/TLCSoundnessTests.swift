import FormalSupport
import TLACore
import TLC
import Testing

@Suite("TLC Soundness Regressions (Audit F16, F17, F18, H6, H10)")
struct TLCSoundnessTests {
    @Test("F16: integer division uses TLA+ floor semantics matching modulo")
    func f16FloorDivision() throws {
        let floorSpec = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0
            Next == x' = x
            Inv == ((0 - 7) \\div 2 = 0 - 4) /\\ (7 \\div (0 - 2) = 0 - 4) /\\ ((0 - 7) \\div (0 - 2) = 3) /\\ (7 \\div 2 = 3)
            ====
            """
        let truncWrong = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0
            Next == x' = x
            Inv == (0 - 7) \\div 2 = 0 - 3
            ====
            """
        var b1 = Budget(maxSteps: 100_000)
        let m1 = try TLAParser.parse(floorSpec, budget: &b1)
        let cfg = TLAConfig(initName: "Init", nextName: "Next", invariants: ["Inv"], checkDeadlock: false)
        #expect(try TLCChecker.check(module: m1, config: cfg, budget: &b1).verdict == .ok)

        var b2 = Budget(maxSteps: 100_000)
        let m2 = try TLAParser.parse(truncWrong, budget: &b2)
        if case .invariantViolated = try TLCChecker.check(module: m2, config: cfg, budget: &b2).verdict {
            // expected
        } else {
            Issue.record("truncating division (-7 \\div 2 = -3) must violate Inv under TLA+ floor division")
        }
    }

    @Test("F17: liveness catches terminal-state stuttering and obeys <>P semantics")
    func f17LivenessTerminalStutteringAndEventually() throws {
        // l5-terminal: 0 -> 1 (terminal), Live == x = 2 -> MUST BE VIOLATED!
        let terminalUnreached = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0
            Next == x = 0 /\\ x' = 1
            Live == x = 2
            ====
            """
        var b1 = Budget(maxSteps: 100_000)
        let m1 = try TLAParser.parse(terminalUnreached, budget: &b1)
        let cfg = TLAConfig(initName: "Init", nextName: "Next", properties: ["Live"], checkDeadlock: false)
        let r1 = try TLCChecker.checkEventually(module: m1, config: cfg, property: "Live", budget: &b1)
        if case .livenessViolated = r1.verdict {
            // expected
        } else {
            Issue.record("l5-terminal must be livenessViolated, got \(r1.verdict)")
        }

        // l16-terminal-goal: 0 -> 1 (terminal), Live == x = 1 -> HOLDS!
        let terminalGoal = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0
            Next == x = 0 /\\ x' = 1
            Live == x = 1
            ====
            """
        var b2 = Budget(maxSteps: 100_000)
        let m2 = try TLAParser.parse(terminalGoal, budget: &b2)
        #expect(try TLCChecker.checkEventually(module: m2, config: cfg, property: "Live", budget: &b2).verdict == .ok)

        // l4-after-goal: 0 -> 1 -> 2 -> 2, Live == x = 1 -> <>Live HOLDS!
        let afterGoal = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0
            Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 2) \\/ (x = 2 /\\ x' = 2)
            Live == x = 1
            ====
            """
        var b3 = Budget(maxSteps: 100_000)
        let m3 = try TLAParser.parse(afterGoal, budget: &b3)
        #expect(try TLCChecker.checkEventually(module: m3, config: cfg, property: "Live", budget: &b3).verdict == .ok)

        // l18-goal-on-cycle-only: 0 <-> 1, 0 -> 2 -> 2, Live == x = 2 -> VIOLATED (0 <-> 1 never hits 2)!
        let cycleOnly = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0
            Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 0) \\/ (x = 0 /\\ x' = 2) \\/ (x = 2 /\\ x' = 2)
            Live == x = 2
            ====
            """
        var b4 = Budget(maxSteps: 100_000)
        let m4 = try TLAParser.parse(cycleOnly, budget: &b4)
        if case .livenessViolated =
            try TLCChecker.checkEventually(module: m4, config: cfg, property: "Live", budget: &b4).verdict
        {
            // expected
        } else {
            Issue.record("l18-goal-on-cycle-only must be livenessViolated")
        }
    }

    @Test("F18: POR never drops visible actions that affect invariant variables")
    func f18PORVisibilityPreservesInvariantViolation() throws {
        let visible = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x, y
            Init == x = 0 /\\ y = 0
            A == x < 1 /\\ x' = x + 1 /\\ UNCHANGED y
            B == y < 1 /\\ y' = y + 1 /\\ UNCHANGED x
            Next == A \\/ B
            Inv == ~(x = 0 /\\ y = 1)
            ====
            """
        var b = Budget(maxSteps: 100_000)
        let mod = try TLAParser.parse(visible, budget: &b)
        let cfg = TLAConfig(initName: "Init", nextName: "Next", invariants: ["Inv"], checkDeadlock: false)
        let por = try TLCChecker.checkWithPOR(module: mod, config: cfg, budget: &b)
        if case .invariantViolated(let name, _) = por.result.verdict {
            #expect(name == "Inv")
        } else {
            Issue.record("POR must catch Inv violation on visible.tla, got \(por.result.verdict)")
        }
    }

    @Test("H6: simulate returns boundedSafe verdict instead of exhaustive ok")
    func h6SimulateReturnsBoundedSafe() throws {
        let spec = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0
            Next == x < 5 /\\ x' = x + 1
            Inv == x <= 5
            ====
            """
        var b = Budget(maxSteps: 100_000)
        let mod = try TLAParser.parse(spec, budget: &b)
        let cfg = TLAConfig(initName: "Init", nextName: "Next", invariants: ["Inv"], checkDeadlock: false)
        let res = try TLCChecker.simulate(module: mod, config: cfg, traces: 5, maxDepth: 10, seed: 1, budget: &b)
        #expect(res.verdict == .boundedSafe(traces: 5, maxDepth: 10))
        #expect(!res.renderTLA().contains("No error has been found"))
    }

    @Test("H10: mixed-type equality between incompatible scalar types errors instead of silently returning FALSE")
    func h10MixedTypeEquality() throws {
        let spec = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0
            Next == x' = x
            Inv == (1 = TRUE) = FALSE
            ====
            """
        var b = Budget(maxSteps: 100_000)
        let mod = try TLAParser.parse(spec, budget: &b)
        let cfg = TLAConfig(initName: "Init", nextName: "Next", invariants: ["Inv"], checkDeadlock: false)
        #expect(throws: TLAError.self) {
            _ = try TLCChecker.check(module: mod, config: cfg, budget: &b)
        }
    }

    @Test("RT-TLC1 & RT-TLC2: POR respects CONSTRAINT reads and liveness filters states by CONSTRAINT")
    func redTeamTLCPORAndLivenessConstraints() throws {
        // RT-TLC1: POR must not drop interleaving that toggles CONSTRAINT
        let porConstraintSpec = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x, bad
            Init == x = 0 /\\ bad = FALSE
            IncX == x < 1 /\\ x' = x + 1 /\\ UNCHANGED bad
            SetBad == ~bad /\\ bad' = TRUE /\\ UNCHANGED x
            Next == IncX \\/ SetBad
            C == x = 0 \\/ ~bad
            Inv == ~bad
            ====
            """
        var b1 = Budget(maxSteps: 100_000)
        let m1 = try TLAParser.parse(porConstraintSpec, budget: &b1)
        let c1 = TLAConfig(
            initName: "Init",
            nextName: "Next",
            invariants: ["Inv"],
            constraints: ["C"],
            checkDeadlock: false
        )
        let bfs = try TLCChecker.check(module: m1, config: c1, budget: &b1)
        let por = try TLCChecker.checkWithPOR(module: m1, config: c1, budget: &b1)
        if case .invariantViolated = bfs.verdict {} else { Issue.record("BFS expected violation") }
        if case .invariantViolated = por.result.verdict {
        } else {
            Issue.record("POR missed CONSTRAINT-sensitive violation")
        }

        // RT-TLC2: liveness respects CONSTRAINT x <= 2 and finds stuttering violation at x = 2
        let liveConstraintSpec = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0
            Next == x' = x + 1
            C == x <= 2
            Done == x = 5
            ====
            """
        var b2 = Budget(maxSteps: 100_000, maxStates: 50)
        let m2 = try TLAParser.parse(liveConstraintSpec, budget: &b2)
        let c2 = TLAConfig(initName: "Init", nextName: "Next", constraints: ["C"], checkDeadlock: false)
        let live = try TLCChecker.checkEventually(module: m2, config: c2, property: "Done", budget: &b2)
        if case .livenessViolated = live.verdict {
        } else {
            Issue.record("expected liveness violation under CONSTRAINT, got \(live.verdict)")
        }
        #expect(live.distinctStates == 3)
    }
}
