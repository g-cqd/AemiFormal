import FormalSupport
import TLACore
import TLC
import Testing

@Suite("TLC Checkpoint & Resume (Roadmap 0015)")
struct TLCCheckpointTests {
    @Test("Stopping and resuming at arbitrary points yields identical verdict and counts (safe spec)")
    func resumeYieldsIdenticalSafeResult() throws {
        let spec = """
            ---- MODULE DieHard ----
            VARIABLES small, big
            Init == small = 0 /\\ big = 0
            Next ==
                \\/ (small' = 3 /\\ big' = big)
                \\/ (big' = 5 /\\ small' = small)
                \\/ (small' = 0 /\\ big' = big)
                \\/ (big' = 0 /\\ small' = small)
                \\/ (small + big <= 5 /\\ big' = small + big /\\ small' = 0)
                \\/ (small + big > 5 /\\ big' = 5 /\\ small' = small - (5 - big))
                \\/ (small + big <= 3 /\\ small' = small + big /\\ big' = 0)
                \\/ (small + big > 3 /\\ small' = 3 /\\ big' = big - (3 - small))
            TypeOK == small \\in 0..3 /\\ big \\in 0..5
            ====
            """
        var b0 = Budget(maxSteps: 1_000_000)
        let module = try TLAParser.parse(spec, budget: &b0)
        let config = TLAConfig(initName: "Init", nextName: "Next", invariants: ["TypeOK"])
        let baseline = try TLCChecker.check(module: module, config: config, budget: &b0)
        #expect(baseline.verdict == .ok)
        #expect(baseline.distinctStates == 16)

        // Repeatedly pause after every 2 expanded nodes, serialize to bytes, decode, and resume.
        var checkpoint: TLCCheckpoint?
        var chunks = 0
        var finalResult: TLCResult?
        while finalResult == nil {
            var b = Budget(maxSteps: 1_000_000)
            let outcome = try TLCChecker.checkResumable(
                module: module,
                config: config,
                resumeFrom: checkpoint,
                maxExpansions: 2,
                budget: &b
            )
            switch outcome {
                case .completed(let res):
                    finalResult = res
                case .checkpointed(let cp):
                    chunks += 1
                    let bytes = cp.encode()
                    var db = Budget(maxSteps: 1_000_000)
                    let decoded = try TLCCheckpoint.decode(bytes, budget: &db)
                    #expect(decoded == cp)
                    checkpoint = decoded
            }
        }
        #expect(chunks >= 5)
        #expect(finalResult == baseline)
    }

    @Test("Stopping and resuming preserves exact shortest counterexample trace")
    func resumePreservesCounterexampleTrace() throws {
        let spec = """
            ---- MODULE DieHardGoal ----
            VARIABLES small, big
            Init == small = 0 /\\ big = 0
            Next ==
                \\/ (small' = 3 /\\ big' = big)
                \\/ (big' = 5 /\\ small' = small)
                \\/ (small' = 0 /\\ big' = big)
                \\/ (big' = 0 /\\ small' = small)
                \\/ (small + big <= 5 /\\ big' = small + big /\\ small' = 0)
                \\/ (small + big > 5 /\\ big' = 5 /\\ small' = small - (5 - big))
                \\/ (small + big <= 3 /\\ small' = small + big /\\ big' = 0)
                \\/ (small + big > 3 /\\ small' = 3 /\\ big' = big - (3 - small))
            NotSolved == big # 4
            ====
            """
        var b0 = Budget(maxSteps: 1_000_000)
        let module = try TLAParser.parse(spec, budget: &b0)
        let config = TLAConfig(initName: "Init", nextName: "Next", invariants: ["NotSolved"])
        let baseline = try TLCChecker.check(module: module, config: config, budget: &b0)

        var checkpoint: TLCCheckpoint?
        var resumed: TLCResult?
        while resumed == nil {
            var b = Budget(maxSteps: 1_000_000)
            let outcome = try TLCChecker.checkResumable(
                module: module,
                config: config,
                resumeFrom: checkpoint,
                maxExpansions: 3,
                budget: &b
            )
            switch outcome {
                case .completed(let res): resumed = res
                case .checkpointed(let cp):
                    let raw = cp.encode()
                    var db = Budget(maxSteps: 1_000_000)
                    checkpoint = try TLCCheckpoint.decode(raw, budget: &db)
            }
        }
        #expect(resumed == baseline)
    }

    @Test("Corrupted or truncated checkpoint bytes are rejected by checksum")
    func corruptedCheckpointRejected() throws {
        let cp = TLCCheckpoint(
            head: 0,
            transitionsChecked: 0,
            diameter: 0,
            nodes: [
                TLCCheckpoint.Node(
                    state: TLAState(["x": .int(42), "s": .makeSet([.int(1), .int(2)])]),
                    parent: nil,
                    depth: 0,
                    fingerprint: TLAState(["x": .int(42)]).fingerprint128
                )
            ]
        )
        var bytes = cp.encode()
        bytes[bytes.count - 1] ^= 0xFF
        var b = Budget(maxSteps: 100_000)
        #expect(throws: TLAError.self) {
            _ = try TLCCheckpoint.decode(bytes, budget: &b)
        }
        let truncated = Array(bytes.prefix(10))
        #expect(throws: TLAError.self) {
            _ = try TLCCheckpoint.decode(truncated, budget: &b)
        }
    }
}
