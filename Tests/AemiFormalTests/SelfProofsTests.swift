import FormalSupport
import Foundation
import PlusCal
import Symbolic
import TLACore
import TLAPS
import TLC
import Testing

@Suite("Self-Proofs & Mutation Verification (Roadmap 0029)")
struct SelfProofsTests {
    private static func repoRoot() -> URL {
        URL(fileURLWithPath: #filePath)
            .deletingLastPathComponent()
            .deletingLastPathComponent()
            .deletingLastPathComponent()
    }

    private static func loadModel(_ name: String) throws -> String {
        let url = repoRoot().appendingPathComponent("Proofs/models/\(name)")
        return try String(contentsOf: url, encoding: .utf8)
    }

    @Test("FingerprintSet TLA+ model passes TLC and catches mutated probe/capacity overflow")
    func fingerprintSetProofAndMutation() throws {
        let src = try Self.loadModel("FingerprintSet.tla")
        var budget = Budget(maxSteps: 1_000_000)
        let mod = try TLAParser.parse(src, budget: &budget)
        let cfg = TLAConfig(initName: "Init", nextName: "Next", invariants: ["Safe"])
        let res = try TLCChecker.check(module: mod, config: cfg, budget: &budget)
        #expect(res.verdict == .ok)
        #expect(res.distinctStates > 10)

        let mutated = src.replacingOccurrences(of: "/\\ count < capacity", with: "/\\ count <= capacity")
        var b2 = Budget(maxSteps: 1_000_000)
        let mMod = try TLAParser.parse(mutated, budget: &b2)
        let mRes = try TLCChecker.check(module: mMod, config: cfg, budget: &b2)
        guard case .invariantViolated(let inv, _) = mRes.verdict else {
            Issue.record("expected mutated FingerprintSet to violate Safe, got \(mRes.verdict)")
            return
        }
        #expect(inv == "Safe")
    }

    @Test("TLCCheckerBFS TLA+ model passes both TLC and unbounded Symbolic IC3, and catches mutated frontier")
    func bfsCheckpointProofAndMutation() throws {
        let src = try Self.loadModel("TLCCheckerBFS.tla")
        var b1 = Budget(maxSteps: 1_000_000)
        let mod = try TLAParser.parse(src, budget: &b1)
        let res = try TLCChecker.check(
            module: mod,
            config: TLAConfig(initName: "Init", nextName: "Next", invariants: ["Safe"]),
            budget: &b1
        )
        #expect(res.verdict == .ok)

        var b2 = Budget(maxSteps: 2_000_000)
        let sym = try SymbolicChecker.checkIC3(
            module: mod,
            config: SymbolicConfig(initName: "Init", nextName: "Next", invariantName: "Safe", bitWidth: 8),
            budget: &b2
        )
        guard case .proved = sym else {
            Issue.record("expected Symbolic IC3 to prove TLCCheckerBFS Safe, got \(sym)")
            return
        }

        let mutated = src.replacingOccurrences(
            of: "ExpandSeen ==\n    /\\ head < total",
            with: "ExpandSeen ==\n    /\\ head <= total"
        )
        var b3 = Budget(maxSteps: 2_000_000)
        let mMod = try TLAParser.parse(mutated, budget: &b3)
        let mSym = try SymbolicChecker.checkIC3(
            module: mMod,
            config: SymbolicConfig(initName: "Init", nextName: "Next", invariantName: "Safe", bitWidth: 8),
            budget: &b3
        )
        guard case .counterexample = mSym else {
            Issue.record("expected mutated TLCCheckerBFS to produce counterexample, got \(mSym)")
            return
        }
    }

    @Test("PORIndependent model proves safety with ample-set reduction and catches mutated bound")
    func porProofAndMutation() throws {
        let src = try Self.loadModel("PORIndependent.tla")
        var b1 = Budget(maxSteps: 500_000)
        let mod = try TLAParser.parse(src, budget: &b1)
        let cfg = TLAConfig(initName: "Init", nextName: "Next", invariants: ["Safe"], checkDeadlock: false)
        let por = try TLCChecker.checkWithPOR(module: mod, config: cfg, budget: &b1)
        #expect(por.result.verdict == .ok)
        #expect(por.result.distinctStates <= 64)

        let mutated = src.replacingOccurrences(of: "StepB == b < 3", with: "StepB == b <= 3")
        var b2 = Budget(maxSteps: 500_000)
        let mMod = try TLAParser.parse(mutated, budget: &b2)
        let mPor = try TLCChecker.checkWithPOR(module: mMod, config: cfg, budget: &b2)
        guard case .invariantViolated(let inv, _) = mPor.result.verdict else {
            Issue.record("expected mutated PORIndependent to fail Safe, got \(mPor.result.verdict)")
            return
        }
        #expect(inv == "Safe")
    }

    @Test("CheckpointProtocol PlusCal model translates and passes TLC, and catches mutated invariant")
    func plusCalCheckpointProofAndMutation() throws {
        let pcal = try Self.loadModel("CheckpointProtocol.pcal")
        var b1 = Budget(maxSteps: 1_000_000)
        let mod = try PlusCalTranslator.translateToModule(pcal, budget: &b1)
        let cfg = TLAConfig(initName: "Init", nextName: "Next", invariants: ["CheckpointSafe"], checkDeadlock: false)
        let res = try TLCChecker.check(module: mod, config: cfg, budget: &b1)
        #expect(res.verdict == .ok)

        let mutated = pcal.replacingOccurrences(of: "saved := head;", with: "saved := head + 10;")
        var b2 = Budget(maxSteps: 1_000_000)
        let mMod = try PlusCalTranslator.translateToModule(mutated, budget: &b2)
        let mRes = try TLCChecker.check(module: mMod, config: cfg, budget: &b2)
        guard case .invariantViolated(let inv, _) = mRes.verdict else {
            Issue.record("expected mutated PlusCal CheckpointProtocol to violate CheckpointSafe, got \(mRes.verdict)")
            return
        }
        #expect(inv == "CheckpointSafe")
    }

    @Test("InductiveBudget TLAPS structured proof discharges all steps and rejects mutated transition")
    func tlapsBudgetProofAndMutation() throws {
        let src = try Self.loadModel("InductiveBudget.tlaps.tla")
        var b1 = Budget(maxSteps: 2_000_000)
        let report = try TLAPSChecker.check(source: src, bitWidth: 8, budget: &b1)
        #expect(report.allProved)
        #expect(report.provedCount == 3)

        let mutated = src.replacingOccurrences(of: "used < limit", with: "used <= limit")
        var b2 = Budget(maxSteps: 2_000_000)
        let mReport = try TLAPSChecker.check(source: mutated, bitWidth: 8, budget: &b2)
        #expect(!mReport.allProved)
        #expect(mReport.failedCount >= 1)
    }

    @Test("Parallel worker pool protocol is proved for ALL N >= 1 workers via Counting Abstraction and rejects mutant")
    func parallelWorkerPoolParameterizedProof() throws {
        let workerPool = ParameterizedProtocol(
            name: "ParallelWorkerPool",
            states: ["Idle", "Claiming", "Merging"],
            initialState: "Idle",
            transitions: [
                .init(fromState: "Idle", toState: "Claiming"),
                .init(fromState: "Claiming", toState: "Merging", guardExpr: "c_Merging = 0"),
                .init(fromState: "Merging", toState: "Idle")
            ],
            invariantExpr: "c_Merging <= 1"
        )
        var b1 = Budget(maxSteps: 2_000_000)
        let res = try SymbolicCountingAbstraction.verify(workerPool, bitWidth: 8, budget: &b1)
        guard case .proved = res else {
            Issue.record("expected ParallelWorkerPool proved for all N, got \(res)")
            return
        }

        let mutated = ParameterizedProtocol(
            name: "BrokenParallelWorkerPool",
            states: ["Idle", "Merging"],
            initialState: "Idle",
            transitions: [
                .init(fromState: "Idle", toState: "Merging"),
                .init(fromState: "Merging", toState: "Idle")
            ],
            invariantExpr: "c_Merging <= 1"
        )
        var b2 = Budget(maxSteps: 2_000_000)
        let mRes = try SymbolicCountingAbstraction.verify(mutated, bitWidth: 8, budget: &b2)
        guard case .counterexample = mRes else {
            Issue.record("expected mutated ParallelWorkerPool to produce counterexample, got \(mRes)")
            return
        }
    }
}
