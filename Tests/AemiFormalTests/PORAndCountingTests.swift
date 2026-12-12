import FormalSupport
import Symbolic
import TLACore
import TLC
import Testing

@Suite("POR, Assume-Guarantee (0031) & Counting Abstraction (0032)")
struct PORAndCountingTests {
    @Test("Ample-set POR dramatically reduces states on 4 independent processes while preserving verdict")
    func porReducesIndependentInterleavings() throws {
        let spec = """
            ---- MODULE FourIndependent ----
            VARIABLES a, b, c, d
            Init == a = 0 /\\ b = 0 /\\ c = 0 /\\ d = 0
            StepA == a < 3 /\\ a' = a + 1 /\\ UNCHANGED << b, c, d >>
            StepB == b < 3 /\\ b' = b + 1 /\\ UNCHANGED << a, c, d >>
            StepC == c < 3 /\\ c' = c + 1 /\\ UNCHANGED << a, b, d >>
            StepD == d < 3 /\\ d' = d + 1 /\\ UNCHANGED << a, b, c >>
            Next == StepA \\/ StepB \\/ StepC \\/ StepD
            Safe == a <= 3 /\\ b <= 3 /\\ c <= 3 /\\ d <= 3
            ====
            """
        var b1 = Budget(maxSteps: 1_000_000)
        let module = try TLAParser.parse(spec, budget: &b1)
        let config = TLAConfig(initName: "Init", nextName: "Next", invariants: ["Safe"], checkDeadlock: false)

        let full = try TLCChecker.check(module: module, config: config, budget: &b1)
        #expect(full.verdict == .ok)
        #expect(full.distinctStates == 256)

        var b2 = Budget(maxSteps: 1_000_000)
        let por = try TLCChecker.checkWithPOR(module: module, config: config, budget: &b2)
        #expect(por.result.verdict == .ok)
        #expect(por.ampleReductions > 0)
        #expect(por.result.distinctStates <= 20)
    }

    @Test("Ample-set POR still catches an invariant violation on an independent component")
    func porPreservesSafetyBugDetection() throws {
        let spec = """
            ---- MODULE IndependentBug ----
            VARIABLES a, b
            Init == a = 0 /\\ b = 0
            StepA == a < 3 /\\ a' = a + 1 /\\ UNCHANGED b
            StepB == b < 3 /\\ b' = b + 1 /\\ UNCHANGED a
            Next == StepA \\/ StepB
            NoThreeB == b < 3
            ====
            """
        var budget = Budget(maxSteps: 500_000)
        let module = try TLAParser.parse(spec, budget: &budget)
        let config = TLAConfig(initName: "Init", nextName: "Next", invariants: ["NoThreeB"], checkDeadlock: false)
        let por = try TLCChecker.checkWithPOR(module: module, config: config, budget: &budget)
        guard case .invariantViolated(let inv, _) = por.result.verdict else {
            Issue.record("expected POR to catch NoThreeB violation, got \(por.result.verdict)")
            return
        }
        #expect(inv == "NoThreeB")
    }

    @Test("Compositional Assume-Guarantee checks components independently")
    func assumeGuaranteeCompositionalCheck() throws {
        let producerSpec = """
            ---- MODULE Producer ----
            VARIABLES count
            Init == count = 0
            Next == IF count < 4 THEN count' = count + 1 ELSE count' = count
            Guarantee == count >= 0 /\\ count <= 4
            ====
            """
        let consumerSpec = """
            ---- MODULE Consumer ----
            VARIABLES buf
            Init == buf \\in 0..4
            Next == IF buf > 0 THEN buf' = buf - 1 ELSE buf' = buf
            Guarantee == buf >= 0 /\\ buf <= 4
            ====
            """
        var budget = Budget(maxSteps: 500_000)
        let prodMod = try TLAParser.parse(producerSpec, budget: &budget)
        let consMod = try TLAParser.parse(consumerSpec, budget: &budget)
        let report = try TLCChecker.checkAssumeGuarantee(
            components: [
                AssumeGuaranteeComponent(
                    name: "Producer",
                    module: prodMod,
                    config: TLAConfig(initName: "Init", nextName: "Next", invariants: ["Guarantee"])
                ),
                AssumeGuaranteeComponent(
                    name: "Consumer",
                    module: consMod,
                    config: TLAConfig(initName: "Init", nextName: "Next", invariants: ["Guarantee"])
                )
            ],
            budget: &budget
        )
        #expect(report.allPassed)
        #expect(report.componentResults.count == 2)
    }

    @Test("Counting abstraction proves parameterized N-process mutex for ALL N simultaneously")
    func countingAbstractionProvesParameterizedMutex() throws {
        let mutex = ParameterizedProtocol(
            name: "ParamMutex",
            states: ["Idle", "Wait", "Crit"],
            initialState: "Idle",
            transitions: [
                .init(fromState: "Idle", toState: "Wait"),
                .init(fromState: "Wait", toState: "Crit", guardExpr: "c_Crit = 0"),
                .init(fromState: "Crit", toState: "Idle")
            ],
            invariantExpr: "c_Crit <= 1"
        )
        var budget = Budget(maxSteps: 2_000_000)
        let res = try SymbolicCountingAbstraction.verify(mutex, bitWidth: 16, budget: &budget)
        guard case .proved = res else {
            Issue.record("expected parameterized mutex proved for all N, got \(res)")
            return
        }
    }

    @Test("Counting abstraction finds parameterized counterexample for broken N-process lock")
    func countingAbstractionRefutesBrokenMutex() throws {
        let broken = ParameterizedProtocol(
            name: "BrokenParamMutex",
            states: ["Idle", "Crit"],
            initialState: "Idle",
            transitions: [
                .init(fromState: "Idle", toState: "Crit"),  // Missing c_Crit = 0 guard!
                .init(fromState: "Crit", toState: "Idle")
            ],
            invariantExpr: "c_Crit <= 1"
        )
        var budget = Budget(maxSteps: 2_000_000)
        let res = try SymbolicCountingAbstraction.verify(broken, bitWidth: 16, budget: &budget)
        guard case .counterexample(let trace, _) = res else {
            Issue.record("expected counterexample for broken parameterized lock, got \(res)")
            return
        }
        #expect(trace.count >= 3)
        let last = trace.last ?? [:]
        #expect(last["c_Crit"] == .int(2))
    }
}
