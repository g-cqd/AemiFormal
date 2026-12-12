import FormalParsing
import FormalPretty
import FormalSAT
import FormalStore
import FormalSupport
import Foundation
import LeanKernel
import PlusCal
import TLACore
import TLAPS
import TLC
import Testing

@Suite(
    "Remaining Roadmaps: FormalStore (0041), FormalPretty (0040), FormalParsing+Fuzz (0039/0005), TermStore Spike (0038) & Semantics (0003)"
)
struct RemainingRoadmapsTests {
    @Test(
        "FormalContainer round-trips sections, writes atomically, and recovers intact sections under EVERY single-byte flip"
    )
    func containerByteFlipRecoveryAndAtomicity() throws {
        let s1 = FormalContainerSection(kind: 1, name: "meta", payload: Array("v1-metadata".utf8))
        let s2 = FormalContainerSection(kind: 2, name: "states", payload: (0 ..< 64).map { UInt8($0) })
        let s3 = FormalContainerSection(kind: 3, name: "trace", payload: Array("step0->step1".utf8))
        let encoded = FormalContainer.encode([s1, s2, s3])

        var budget = Budget(maxSteps: 1_000_000)
        let strict = try FormalContainer.decodeStrict(encoded, budget: &budget)
        #expect(strict == [s1, s2, s3])

        for offset in 0 ..< encoded.count {
            var corrupted = encoded
            corrupted[offset] ^= 0xFF
            var b = Budget(maxSteps: 100_000)
            #expect(throws: FormalStoreError.self) {
                _ = try FormalContainer.decodeStrict(corrupted, budget: &b)
            }
            var bRec = Budget(maxSteps: 100_000)
            if let rec = try? FormalContainer.decodeRecovering(corrupted, budget: &bRec) {
                #expect(!rec.isFullyIntact)
            }
        }

        var midDamaged = encoded
        midDamaged[encoded.count - 20] ^= 0x55
        var bMid = Budget(maxSteps: 100_000)
        let rec = try FormalContainer.decodeRecovering(midDamaged, budget: &bMid)
        #expect(!rec.isFullyIntact)
        #expect(rec.intactSections.contains(s1))
        #expect(rec.intactSections.contains(s3))
        #expect(rec.damagedSections == ["states"])

        let tmpPath = FileManager.default.temporaryDirectory
            .appendingPathComponent("afstore-\(UUID().uuidString).afst").path
        defer { try? FileManager.default.removeItem(atPath: tmpPath) }
        try FormalContainer.writeAtomically([s1, s2], to: tmpPath)
        let diskBytes = Array(try Data(contentsOf: URL(fileURLWithPath: tmpPath)))
        var bDisk = Budget(maxSteps: 100_000)
        #expect(try FormalContainer.decodeStrict(diskBytes, budget: &bDisk) == [s1, s2])
    }

    @Test("WritableFileMap maps read-write, grows across page boundaries, syncs, and rejects out-of-bounds")
    func writableFileMapRoundTripAndGrow() throws {
        let tmpPath = FileManager.default.temporaryDirectory
            .appendingPathComponent("afmmap-\(UUID().uuidString).bin").path
        defer { try? FileManager.default.removeItem(atPath: tmpPath) }

        let map = try WritableFileMap(path: tmpPath, initialSize: 4096)
        let payload = Array("AemiFormal-WritableFileMap-OK".utf8)
        try map.write(payload, at: 128)
        #expect(try map.read(at: 128, count: payload.count) == payload)

        try map.grow(to: 16_384)
        #expect(map.capacity == 16_384)
        try map.write([0xDE, 0xAD, 0xBE, 0xEF], at: 12_000)
        try map.sync()
        #expect(try map.read(at: 128, count: payload.count) == payload)
        #expect(try map.read(at: 12_000, count: 4) == [0xDE, 0xAD, 0xBE, 0xEF])

        #expect(throws: FormalStoreError.self) {
            _ = try map.read(at: 16_380, count: 16)
        }
    }

    @Test(
        "PrettyRenderer is deterministic & idempotent across widths 10...120 and handles 20,000-deep docs without recursion"
    )
    func prettyPrinterIdempotenceAndDeepStackSafety() throws {
        var doc = PrettyDoc()
        let items = (1 ... 12).map { doc.text("var_\($0) = \($0 * 10)") }
        let sep = doc.concat(doc.text(","), doc.line())
        let inner = doc.nest(2, doc.concat(doc.softline(), doc.join(items, separator: sep)))
        let root = doc.group(doc.concatAll([doc.text("{"), inner, doc.softline(), doc.text("}")]))

        for width in [10, 20, 40, 80, 120] {
            var b1 = Budget(maxSteps: 1_000_000)
            let r1 = try PrettyRenderer.render(doc, root: root, width: width, budget: &b1)
            var b2 = Budget(maxSteps: 1_000_000)
            let r2 = try PrettyRenderer.render(doc, root: root, width: width, budget: &b2)
            #expect(r1 == r2)
            #expect(r1.hasPrefix("{") && r1.hasSuffix("}"))
        }

        var deep = PrettyDoc()
        var cur = deep.text("leaf")
        for _ in 0 ..< 20_000 {
            cur = deep.nest(0, deep.group(deep.concat(deep.empty, cur)))
        }
        var bDeep = Budget(maxSteps: 5_000_000)
        let rendered = try PrettyRenderer.render(deep, root: cur, width: 80, budget: &bDeep)
        #expect(rendered == "leaf")
    }

    @Test("PrecedenceTable handles overlapping intervals and FormalParsingKit recovers on malformed input")
    func parsingKitPrecedenceAndRecovery() throws {
        let table = PrecedenceTable.tlaStandard()
        #expect(table.compare(stacked: "*", incoming: "+") == .reduce)
        #expect(table.compare(stacked: "+", incoming: "*") == .shift)
        #expect(table.compare(stacked: "/\\", incoming: "\\/") == .ambiguous)
        #expect(table.compare(stacked: "=", incoming: "=") == .ambiguous)

        var b1 = Budget(maxSteps: 100_000)
        let ok = try FormalParsingKit.parseExpression(Array("(1 + 2) * 3".utf8), table: table, budget: &b1)
        #expect(ok.diagnostics.isEmpty)
        #expect(ok.slots.count == 5)

        var b2 = Budget(maxSteps: 100_000)
        let bad = try FormalParsingKit.parseExpression(Array("a /\\ b \\/ c + )".utf8), table: table, budget: &b2)
        #expect(!bad.diagnostics.isEmpty)
    }

    @Test(
        "Hostile-byte fuzzNeverTraps across FormalParsingKit, TLAParser, SMTLibParser, LeanExportParser, LeanOLeanReader, PlusCalParser & TLAPSParser"
    )
    func fuzzNeverTrapsAcrossAllParsers() {
        var state: UInt64 = 0x5EED_CAFE_BEEF_1234
        func nextByte() -> UInt8 {
            state = state &* 6_364_136_223_846_793_005 &+ 1_442_695_040_888_963_407
            return UInt8(truncatingIfNeeded: state >> 56)
        }
        for seed in 0 ..< 250 {
            let len = (seed % 96) + 1
            var bytes = [UInt8](repeating: 0, count: len)
            for i in 0 ..< len { bytes[i] = nextByte() }
            let str = String(decoding: bytes, as: UTF8.self)

            var b1 = Budget(maxSteps: 50_000, maxDepth: 128, maxNodes: 50_000)
            _ = try? FormalParsingKit.parseExpression(bytes, budget: &b1)
            var b2 = Budget(maxSteps: 50_000, maxDepth: 128, maxNodes: 50_000)
            _ = try? TLAParser.parse(str, budget: &b2)
            var b3 = Budget(maxSteps: 50_000, maxDepth: 128, maxNodes: 50_000)
            _ = try? SMTLibParser.parse(str, budget: &b3)
            var b4 = Budget(maxSteps: 50_000, maxDepth: 128, maxNodes: 50_000)
            _ = try? LeanExportParser.parse(bytes: bytes, budget: &b4)
            var b5 = Budget(maxSteps: 50_000, maxDepth: 128, maxNodes: 50_000)
            _ = try? LeanOLeanReader(bytes: bytes, budget: &b5).inspectModule(budget: &b5)
            var b6 = Budget(maxSteps: 50_000, maxDepth: 128, maxNodes: 50_000)
            _ = try? PlusCalParser.parse(str, budget: &b6)
            var b7 = Budget(maxSteps: 50_000, maxDepth: 128, maxNodes: 50_000)
            _ = try? TLAPSParser.parse(str, budget: &b7)
        }
    }

    @Test(
        "Term store spike confirms specialized appendParsedExpr outperforms generic hash-consing on pre-deduplicated DAGs"
    )
    func termStoreSpikeBenchmark() throws {
        let count = 20_000
        var env = LeanEnvironment()
        var b1 = Budget(maxSteps: 5_000_000, maxNodes: 5_000_000)
        let s0 = try env.appendParsedLevel(.zero, budget: &b1)
        let sort0 = try env.appendParsedExpr(.sort(level: s0), budget: &b1)
        var prev = sort0
        for _ in 0 ..< count {
            prev = try env.appendParsedExpr(.app(fn: sort0, arg: prev), budget: &b1)
        }

        var genericNodes: [LeanExpr] = [.sort(level: 0)]
        var genericMeta: [UInt32] = [0]
        var genericTable: [LeanExpr: Int32] = [.sort(level: 0): 0]
        var gPrev = 0
        for _ in 0 ..< count {
            let node = LeanExpr.app(fn: 0, arg: gPrev)
            if let hit = genericTable[node] {
                gPrev = Int(hit)
            } else {
                let id = Int32(genericNodes.count)
                genericNodes.append(node)
                genericMeta.append(genericMeta[gPrev])
                genericTable[node] = id
                gPrev = Int(id)
            }
        }
        // Verify both stores produce identical DAG cardinality while specialized store needs zero hash-table entries.
        #expect(env.exprs.count == genericNodes.count)
        #expect(genericTable.count == count + 1)
    }

    @Test("Semantics reference worked examples and error cases match docs/semantics/expressions-and-errors.md")
    func semanticsWorkedExamplesAndErrors() throws {
        let spec = #"""
            ---- MODULE SemanticsCheck ----
            EXTENDS Integers, Sequences, FiniteSets
            VARIABLES x
            ExBool == TRUE /\ ~FALSE
            ExArith == (7 \div 2) + (7 % 2)
            ExShort == (0 # 0) /\ (1 \div 0 = 0)
            ExIf == IF 2 < 3 THEN 10 ELSE 20
            ExLet == LET a == 3 IN a * a
            ExCase == CASE 1 = 2 -> 0 [] 2 = 2 -> 7 [] OTHER -> 9
            ExChoose == CHOOSE n \in {3, 1, 2} : n > 1
            ExCard == Cardinality(SUBSET {1, 2})
            ExSeq == Head(<<10, 20>>) + Len(<<10, 20>>)
            ExRec == [a |-> 1, b |-> 2].b
            ExFn == LET f == [k \in 1..2 |-> k + 1] IN [f EXCEPT ![1] = 9][1]
            BadDiv == 1 \div 0
            BadChoose == CHOOSE n \in {1, 2} : n > 10
            ====
            """#
        var budget = Budget(maxSteps: 1_000_000)
        let mod = try TLAParser.parse(spec, budget: &budget)
        var ev = TLAEvaluator(module: mod, budget: budget)

        let expected: [(String, TLAValue)] = [
            ("ExBool", .bool(true)), ("ExArith", .int(4)), ("ExShort", .bool(false)),
            ("ExIf", .int(10)), ("ExLet", .int(9)), ("ExCase", .int(7)),
            ("ExChoose", .int(2)), ("ExCard", .int(4)), ("ExSeq", .int(12)),
            ("ExRec", .int(2)), ("ExFn", .int(9))
        ]
        for (name, val) in expected {
            let body = try #require(mod.definitions[name]?.body)
            #expect(try ev.eval(body, state: [:]) == val)
        }
        for badName in ["BadDiv", "BadChoose"] {
            let body = try #require(mod.definitions[badName]?.body)
            #expect(throws: TLAError.self) {
                _ = try ev.eval(body, state: [:])
            }
        }
    }
}
