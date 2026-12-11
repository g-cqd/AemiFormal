import FormalSupport
import TLACore
import TLC
import Testing

@Suite("TLC Fairness (WF/SF), TLAInstance & Simulation (Roadmaps 0006, 0016, 0019)")
struct TLCAdvancedTests {
    @Test("weak fairness WF eliminates stuttering cycles while catching genuine starvation")
    func weakFairnessChecks() throws {
        let spec = """
            ---- MODULE FairCounter ----
            EXTENDS Naturals
            VARIABLE x
            Init == x = 0
            Inc == x < 2 /\\ x' = x + 1
            Stutter == x' = x
            Next == Inc \\/ Stutter
            Done == x = 2
            ====
            """
        var budget = Budget(maxSteps: 100_000)
        let mod = try TLAParser.parse(spec, budget: &budget)
        let cfg = try TLAConfig.parse("INIT Init\nNEXT Next\n", budget: &budget)

        // Without fairness: stuttering at x = 0 violates <>Done.
        let unfair = try TLCChecker.checkEventually(module: mod, config: cfg, property: "Done", budget: &budget)
        if case .livenessViolated(let name, _, _) = unfair.verdict {
            #expect(name == "Done")
        } else {
            Issue.record("expected unfair stuttering violation, got \(unfair.verdict)")
        }

        // With WF(Inc): Inc is continuously enabled whenever x < 2, so <>Done holds!
        let fair = try TLCChecker.checkEventually(
            module: mod,
            config: cfg,
            property: "Done",
            fairness: [.init(kind: .weak, actionName: "Inc")],
            budget: &budget
        )
        #expect(fair.verdict == .ok)
    }

    @Test("strong fairness SF succeeds where weak fairness WF fails on intermittent gate")
    func strongVsWeakFairness() throws {
        let spec = """
            ---- MODULE Gate ----
            EXTENDS Naturals
            VARIABLES open, done
            Init == open = FALSE /\\ done = FALSE
            Toggle == done = FALSE /\\ open' = ~open /\\ done' = done
            Enter == open = TRUE /\\ done = FALSE /\\ done' = TRUE /\\ open' = open
            Stay == done = TRUE /\\ UNCHANGED <<open, done>>
            Next == Toggle \\/ Enter \\/ Stay
            Reached == done = TRUE
            ====
            """
        var budget = Budget(maxSteps: 100_000)
        let mod = try TLAParser.parse(spec, budget: &budget)
        let cfg = try TLAConfig.parse("INIT Init\nNEXT Next\n", budget: &budget)

        // Under WF(Enter): Toggle can flip open FALSE<->TRUE forever, so Enter is NOT continuously enabled -> fails!
        let wf = try TLCChecker.checkEventually(
            module: mod,
            config: cfg,
            property: "Reached",
            fairness: [.init(kind: .weak, actionName: "Enter")],
            budget: &budget
        )
        if case .livenessViolated = wf.verdict {
            // expected
        } else {
            Issue.record("expected WF(Enter) to fail on intermittent Toggle cycle, got \(wf.verdict)")
        }

        // Under SF(Enter): Enter IS enabled infinitely often along Toggle cycle -> MUST eventually fire -> ok!
        let sf = try TLCChecker.checkEventually(
            module: mod,
            config: cfg,
            property: "Reached",
            fairness: [.init(kind: .strong, actionName: "Enter")],
            budget: &budget
        )
        #expect(sf.verdict == .ok)
    }

    @Test("TLAInstance instantiates module definitions with prefix and variable substitution")
    func instanceSubstitution() throws {
        let subSpec = """
            ---- MODULE SubCounter ----
            EXTENDS Naturals
            VARIABLE v
            Init == v = 0
            Step == v < 2 /\\ v' = v + 1 \\/ v = 2 /\\ v' = 2
            Safe == v <= 2
            ====
            """
        let hostSpec = """
            ---- MODULE Host ----
            EXTENDS Naturals
            VARIABLE c
            ====
            """
        var budget = Budget(maxSteps: 100_000)
        let subMod = try TLAParser.parse(subSpec, budget: &budget)
        var hostMod = try TLAParser.parse(hostSpec, budget: &budget)
        try TLAInstance.instantiate(
            module: subMod,
            into: &hostMod,
            prefix: "C",
            substitutions: ["v": "c"],
            budget: &budget
        )
        let cfg = try TLAConfig.parse("INIT C!Init\nNEXT C!Step\nINVARIANT C!Safe\n", budget: &budget)
        let res = try TLCChecker.check(module: hostMod, config: cfg, budget: &budget)
        #expect(res.verdict == .ok)
        #expect(res.distinctStates == 3)
    }

    @Test("deterministic simulate discovers DieHard solution and passes safe spec")
    func deterministicSimulation() throws {
        let dieHard = """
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
        let mod = try TLAParser.parse(dieHard, budget: &budget)
        let cfg = try TLAConfig.parse("INIT Init\nNEXT Next\nINVARIANT NotSolved\n", budget: &budget)
        let res = try TLCChecker.simulate(
            module: mod,
            config: cfg,
            traces: 200,
            maxDepth: 40,
            seed: 42,
            budget: &budget
        )
        if case .invariantViolated(let inv, let trace) = res.verdict {
            #expect(inv == "NotSolved")
            #expect(trace.last?["big"] == .int(4))
        } else {
            Issue.record("expected simulate to find big = 4, got \(res.verdict)")
        }
    }

    @Test("SYMMETRY Permutations(Nodes) collapses symmetric states from 8 to 4 while preserving safety")
    func symmetryStateSpaceReduction() throws {
        let spec = """
            ---- MODULE SymNodes ----
            EXTENDS FiniteSets, TLC
            CONSTANT Nodes
            VARIABLE active
            Sym == Permutations(Nodes)
            Init == active = {}
            Join(n) == n \\notin active /\\ active' = active \\cup {n}
            Leave(n) == n \\in active /\\ active' = active \\ {n}
            Next == \\E n \\in Nodes : Join(n) \\/ Leave(n)
            Bounded == Cardinality(active) <= 3
            ====
            """
        var budget = Budget(maxSteps: 500_000)
        let mod = try TLAParser.parse(spec, budget: &budget)
        let cfgPlain = try TLAConfig.parse(
            "INIT Init\nNEXT Next\nCONSTANT Nodes = {n1, n2, n3}\nINVARIANT Bounded\n",
            budget: &budget
        )
        let cfgSym = try TLAConfig.parse(
            "INIT Init\nNEXT Next\nCONSTANT Nodes = {n1, n2, n3}\nSYMMETRY Sym\nINVARIANT Bounded\n",
            budget: &budget
        )
        let plain = try TLCChecker.check(module: mod, config: cfgPlain, budget: &budget)
        let sym = try TLCChecker.check(module: mod, config: cfgSym, budget: &budget)
        #expect(plain.verdict == .ok)
        #expect(sym.verdict == .ok)
        #expect(plain.distinctStates == 8)  // 2^3 subsets of {n1, n2, n3}
        #expect(sym.distinctStates == 4)  // cardinalities 0, 1, 2, 3 up to symmetry!
    }
}
