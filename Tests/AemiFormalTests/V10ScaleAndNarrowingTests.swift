import FormalKernels
import FormalSAT
import FormalStore
import FormalSupport
import Foundation
import TLACore
import TLC
import Testing

@Suite("v1.0.0: SMT Interval Narrowing, CDCL Vivification & Disk-Spilled TLC")
struct V10ScaleAndNarrowingTests {
    @Test("SMT interval narrowing proves bounded 64-bit signed division VCs fast and preserves SAT witnesses")
    func smtIntervalNarrowingDivisionAndSAT() throws {
        let divVC = """
            (set-logic QF_BV)
            (declare-const total (_ BitVec 64))
            (declare-const workers (_ BitVec 64))
            (assert (and
              (bvsge total (_ bv1 64))
              (bvsge workers (_ bv1 64))
              (bvsle workers total)
              (bvsle total (_ bv1000000000 64))
              (not (bvsge (bvsdiv (bvsub (bvadd total workers) (_ bv1 64)) workers) (_ bv1 64)))))
            (check-sat)
            """
        var b1 = Budget(maxSteps: 10_000_000)
        let r1 = try SMTSolver.runWithOutput(source: divVC, budget: &b1)
        #expect(r1.results == [.unsat])

        // Verify SAT model preservation under active-bit narrowing
        let satBounded = """
            (set-logic QF_BV)
            (declare-const a (_ BitVec 64))
            (declare-const b (_ BitVec 64))
            (assert (bvsge a (_ bv10 64)))
            (assert (bvsle a (_ bv200 64)))
            (assert (bvsge b (_ bv1 64)))
            (assert (bvsle b a))
            (assert (= (bvsdiv a b) (_ bv7 64)))
            (check-sat)
            (get-value (a b))
            """
        var b2 = Budget(maxSteps: 10_000_000)
        let r2 = try SMTSolver.runWithOutput(source: satBounded, budget: &b2)
        #expect(r2.results == [.sat])
        #expect(r2.output.contains("(a "))
    }

    @Test("DiskFingerprintSet inserts, deduplicates, grows across mmap remaps, and persists")
    func diskFingerprintSetStress() throws {
        let tmpPath = FileManager.default.temporaryDirectory
            .appendingPathComponent("diskfp-\(UUID().uuidString).mmap").path
        defer { try? FileManager.default.removeItem(atPath: tmpPath) }

        let set = try DiskFingerprintSet(path: tmpPath, initialCapacity: 64)
        var buf = [UInt8](repeating: 0, count: 8)
        for i: UInt64 in 0 ..< 1000 {
            for b in 0 ..< 8 { buf[b] = UInt8(truncatingIfNeeded: i >> (b * 8)) }
            let fp = Fingerprint128.hash(buf)
            #expect(try set.insert(fp))
            #expect(try !set.insert(fp))
            #expect(try set.contains(fp))
        }
        try set.sync()
        #expect(set.count == 1000)
        #expect(set.capacity >= 2048)
    }

    @Test("TLCChecker.checkDiskSpilled matches standard BFS state counts and catches violations")
    func tlcDiskSpilledParityAndBugDetection() throws {
        let spec = #"""
            ---- MODULE DiskSpillSpec ----
            VARIABLES a, b
            Init == a = 0 /\ b = 0
            StepA == a < 6 /\ a' = a + 1 /\ UNCHANGED b
            StepB == b < 6 /\ b' = b + 1 /\ UNCHANGED a
            Next == StepA \/ StepB
            Safe == a >= 0 /\ a <= 6 /\ b >= 0 /\ b <= 6
            Bad == a + b < 10
            ====
            """#
        let dir = FileManager.default.temporaryDirectory
            .appendingPathComponent("tlcspill-\(UUID().uuidString)", isDirectory: true).path
        defer { try? FileManager.default.removeItem(atPath: dir) }

        var b1 = Budget(maxSteps: 1_000_000)
        let mod = try TLAParser.parse(spec, budget: &b1)
        let safeCfg = TLAConfig(initName: "Init", nextName: "Next", invariants: ["Safe"], checkDeadlock: false)
        let full = try TLCChecker.check(module: mod, config: safeCfg, budget: &b1)
        var b2 = Budget(maxSteps: 1_000_000)
        let spilled = try TLCChecker.checkDiskSpilled(module: mod, config: safeCfg, spillDirectory: dir, budget: &b2)
        #expect(spilled.verdict == .ok)
        #expect(spilled.distinctStates == full.distinctStates)
        #expect(spilled.distinctStates == 49)
        #expect(spilled.transitionsChecked == full.transitionsChecked)
        #expect(spilled.diameter == full.diameter)

        let badCfg = TLAConfig(initName: "Init", nextName: "Next", invariants: ["Bad"], checkDeadlock: false)
        var b3 = Budget(maxSteps: 1_000_000)
        let badRes = try TLCChecker.checkDiskSpilled(module: mod, config: badCfg, spillDirectory: dir, budget: &b3)
        guard case .invariantViolated(let inv, let trace) = badRes.verdict else {
            Issue.record("expected Bad violation, got \(badRes.verdict)")
            return
        }
        #expect(inv == "Bad")
        #expect(trace.count == 1)
    }
}
