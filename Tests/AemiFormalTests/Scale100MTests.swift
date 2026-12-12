import FormalKernels
import FormalSAT
import FormalSupport
import LeanKernel
import TLACore
import TLC
import Testing

@Suite("100M-Scale Streaming, Frontier-Only BFS, Inline SIMD16 & CDCL ReduceDB")
struct Scale100MTests {
    @Test(
        "LeanChecker.checkClassicStream reclaims opaque theorem proofs in bounded memory and catches ill-typed proofs"
    )
    func leanClassicStreamReclaimAndSoundness() throws {
        var lines = [
            "1 #NS 0 P", "2 #NS 0 x", "3 #NS 0 h", "4 #NS 0 t0",
            "0 #ES 0", "1 #EV 0", "2 #EV 1",
            "3 #EP #BD 2 1 2", "4 #EP #BD 1 0 3",
            "5 #EL #BD 2 1 1", "6 #EL #BD 1 0 5", "7 #EL #BD 3 4 1",
            "#THM 4 4 6"
        ]
        var nid = 5
        var eid = 8
        var prev = 4
        for i in 1 ... 50 {
            lines.append("\(nid) #NS 0 t\(i)")
            lines.append("\(eid) #EC \(prev)")
            var cur = eid
            for _ in 0 ..< 10 {
                let nxt = cur + 1
                lines.append("\(nxt) #EA 7 \(cur)")
                cur = nxt
            }
            lines.append("#THM \(nid) 4 \(cur)")
            prev = nid
            nid += 1
            eid = cur + 1
        }
        let payload = [UInt8]((lines.joined(separator: "\n") + "\n").utf8)
        var offset = 0
        var budget = Budget(maxSteps: 10_000_000, maxNodes: 100_000)
        let report = try LeanChecker.checkClassicStream(
            readChunk: { () throws(LeanError) -> [UInt8] in
                guard offset < payload.count else { return [] }
                let end = min(payload.count, offset + 128)  // Tiny chunks to exercise cross-chunk line boundaries!
                let slice = Array(payload[offset ..< end])
                offset = end
                return slice
            },
            reclaimTheoremProofs: true,
            budget: &budget
        )
        #expect(report.checkedDeclarations == 51)
        #expect(report.reclaimedProofExprs == 550)
        #expect(report.retainedExprNodes == 8)
        #expect(report.peakExprNodes <= 20)

        // Soundness: an ill-typed theorem MUST fail loudly in streaming mode!
        let badExport = [UInt8](
            """
            1 #NS 0 bad
            0 #ES 0
            #THM 1 0 0
            """
            .utf8
        )
        var badOffset = 0
        var b2 = Budget(maxSteps: 100_000)
        #expect(throws: LeanError.self) {
            _ = try LeanChecker.checkClassicStream(
                readChunk: { () throws(LeanError) -> [UInt8] in
                    guard badOffset < badExport.count else { return [] }
                    badOffset = badExport.count
                    return badExport
                },
                budget: &b2
            )
        }
    }

    @Test("TLCChecker.checkFrontierOnly matches standard BFS counts and detects invariant violations & deadlocks")
    func tlcFrontierOnlyParityAndDetection() throws {
        let spec = #"""
            ---- MODULE FrontierParity ----
            VARIABLES a, b
            Init == a = 0 /\ b = 0
            StepA == a < 5 /\ a' = a + 1 /\ UNCHANGED b
            StepB == b < 5 /\ b' = b + 1 /\ UNCHANGED a
            Next == StepA \/ StepB
            Safe == a >= 0 /\ a <= 5 /\ b >= 0 /\ b <= 5
            Broken == a + b < 8
            ====
            """#
        var b1 = Budget(maxSteps: 1_000_000)
        let mod = try TLAParser.parse(spec, budget: &b1)
        let safeCfg = TLAConfig(initName: "Init", nextName: "Next", invariants: ["Safe"], checkDeadlock: false)
        let full = try TLCChecker.check(module: mod, config: safeCfg, budget: &b1)
        var b2 = Budget(maxSteps: 1_000_000)
        let front = try TLCChecker.checkFrontierOnly(module: mod, config: safeCfg, budget: &b2)
        #expect(front.verdict == .ok)
        #expect(front.distinctStates == full.distinctStates)
        #expect(front.transitionsChecked == full.transitionsChecked)
        #expect(front.diameter == full.diameter)

        // Invariant violation detection:
        let brokenCfg = TLAConfig(initName: "Init", nextName: "Next", invariants: ["Broken"], checkDeadlock: false)
        var b3 = Budget(maxSteps: 1_000_000)
        let broken = try TLCChecker.checkFrontierOnly(module: mod, config: brokenCfg, budget: &b3)
        guard case .invariantViolated(let inv, let trace) = broken.verdict else {
            Issue.record("expected Broken violation, got \(broken.verdict)")
            return
        }
        #expect(inv == "Broken")
        #expect(trace.count == 1)

        // Deadlock detection:
        let deadCfg = TLAConfig(initName: "Init", nextName: "Next", invariants: ["Safe"], checkDeadlock: true)
        var b4 = Budget(maxSteps: 1_000_000)
        let dead = try TLCChecker.checkFrontierOnly(module: mod, config: deadCfg, budget: &b4)
        guard case .deadlock(let deadTrace) = dead.verdict else {
            Issue.record("expected deadlock, got \(dead.verdict)")
            return
        }
        #expect(deadTrace.count == 1)
    }

    @Test("CDCLSolver proves Pigeonhole PHP(6,5) UNSAT with LBD & reduceDB active")
    func cdclProvesHardPigeonholeWithReduceDB() throws {
        // PHP(6, 5): 6 pigeons into 5 holes (30 variables, 81 clauses, high-conflict UNSAT).
        let pigeons = 6
        let holes = 5
        var solver = CDCLSolver(recordProof: false)
        for _ in 0 ..< (pigeons * holes) { _ = solver.newVariable() }
        // Each pigeon must occupy at least one hole.
        for p in 0 ..< pigeons {
            let clause = (0 ..< holes).map { h in SATLiteral(variable: p * holes + h, isNegated: false) }
            let added = solver.addClause(clause)
            #expect(added)
        }
        // No two pigeons may share the same hole.
        for h in 0 ..< holes {
            for p1 in 0 ..< pigeons {
                for p2 in (p1 + 1) ..< pigeons {
                    let l1 = SATLiteral(variable: p1 * holes + h, isNegated: true)
                    let l2 = SATLiteral(variable: p2 * holes + h, isNegated: true)
                    let added = solver.addClause([l1, l2])
                    #expect(added)
                }
            }
        }
        var budget = Budget(maxSteps: 5_000_000)
        let result = try solver.solve(budget: &budget)
        guard case .unsat = result else {
            Issue.record("expected PHP(6,5) UNSAT, got \(result)")
            return
        }
    }

    @Test("Inline SIMD16 FingerprintSet handles 50,000 inserts, duplicates, and triangular growth cleanly")
    func fingerprintSet50kStress() {
        var set = FingerprintSet(initialCapacity: 16)
        var buf = [UInt8](repeating: 0, count: 8)
        for i: UInt64 in 0 ..< 50_000 {
            for b in 0 ..< 8 { buf[b] = UInt8(truncatingIfNeeded: i >> (b * 8)) }
            let fp = Fingerprint128.hash(buf)
            let inserted = set.insert(fp)
            let duplicate = set.insert(fp)
            #expect(inserted)
            #expect(!duplicate)
            #expect(set.contains(fp))
        }
        #expect(set.count == 50_000)
    }
}
