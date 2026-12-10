import FormalSupport
import LeanKernel
import Testing

@Suite("LeanOLeanReader binary container")
struct LeanOLeanReaderTests {
    private static func appendUInt16LE(_ v: UInt16, to buf: inout [UInt8]) {
        buf.append(UInt8(v & 0xFF))
        buf.append(UInt8((v >> 8) & 0xFF))
    }

    private static func appendUInt64LE(_ v: UInt64, to buf: inout [UInt8]) {
        for s in 0 ..< 8 { buf.append(UInt8((v >> (s * 8)) & 0xFF)) }
    }

    private static func pad8(_ buf: inout [UInt8]) {
        while (buf.count & 7) != 0 { buf.append(0) }
    }

    private static func buildSyntheticOLean(leanVersion: String, gitHash: String, constName: String) -> [UInt8] {
        let baseAddr: UInt64 = 0x0000_0010_0000_0000
        var buf = [UInt8](repeating: 0, count: 96)
        // Magic "olean" + version 2 + flags 1 (GMP)
        let magic: [UInt8] = [0x6F, 0x6C, 0x65, 0x61, 0x6E, 2, 1]
        for (i, b) in magic.enumerated() { buf[i] = b }
        for (i, b) in leanVersion.utf8.prefix(33).enumerated() { buf[7 + i] = b }
        for (i, b) in gitHash.utf8.prefix(40).enumerated() { buf[40 + i] = b }
        for s in 0 ..< 8 { buf[80 + s] = UInt8((baseAddr >> (s * 8)) & 0xFF) }

        // 1. LeanString for constName
        let strOff = buf.count
        let utf8 = Array(constName.utf8) + [0]
        buf.append(contentsOf: [0, 0, 0, 0, 0, 0, 0, LeanOLeanReader.stringTag])
        appendUInt64LE(UInt64(utf8.count), to: &buf)
        appendUInt64LE(UInt64(utf8.count), to: &buf)
        appendUInt64LE(UInt64(constName.unicodeScalars.count), to: &buf)
        buf.append(contentsOf: utf8)
        pad8(&buf)

        // 2. Lean.Name.str(.anonymous, constName) -> tag 1, 2 object fields, 8 scalar hash bytes
        let nameOff = buf.count
        buf.append(contentsOf: [0, 0, 0, 0])
        appendUInt16LE(32, to: &buf)
        buf.append(contentsOf: [2, 1])  // numObjs=2, tag=1
        appendUInt64LE(1, to: &buf)  // scalar 0 = Name.anonymous
        appendUInt64LE(baseAddr + UInt64(strOff), to: &buf)
        appendUInt64LE(0, to: &buf)  // hash

        // 3. Array of 1 Name (constNames)
        let namesArrOff = buf.count
        buf.append(contentsOf: [0, 0, 0, 0, 0, 0, 0, LeanOLeanReader.arrayTag])
        appendUInt64LE(1, to: &buf)
        appendUInt64LE(1, to: &buf)
        appendUInt64LE(baseAddr + UInt64(nameOff), to: &buf)

        // 4. Empty Array (for imports, constants, extraConstNames, entries)
        let emptyArrOff = buf.count
        buf.append(contentsOf: [0, 0, 0, 0, 0, 0, 0, LeanOLeanReader.arrayTag])
        appendUInt64LE(0, to: &buf)
        appendUInt64LE(0, to: &buf)

        // 5. Root ModuleData ctor (tag 0, 5 object fields, 1 scalar byte isModule=0)
        let rootOff = buf.count
        buf.append(contentsOf: [0, 0, 0, 0])
        appendUInt16LE(49, to: &buf)
        buf.append(contentsOf: [5, 0])
        appendUInt64LE(baseAddr + UInt64(emptyArrOff), to: &buf)  // imports
        appendUInt64LE(baseAddr + UInt64(namesArrOff), to: &buf)  // constNames
        appendUInt64LE(baseAddr + UInt64(namesArrOff), to: &buf)  // constants (1 entry)
        appendUInt64LE(baseAddr + UInt64(emptyArrOff), to: &buf)  // extraConstNames
        appendUInt64LE(baseAddr + UInt64(emptyArrOff), to: &buf)  // entries
        buf.append(0)
        pad8(&buf)

        let rootPtr = baseAddr + UInt64(rootOff)
        for s in 0 ..< 8 { buf[88 + s] = UInt8((rootPtr >> (s * 8)) & 0xFF) }
        return buf
    }

    @Test("decodes valid v2 olean header, compacted objects, Name, and ModuleData")
    func decodesValidSyntheticOLean() throws {
        let bytes = Self.buildSyntheticOLean(
            leanVersion: "4.21.0",
            gitHash: "0123456789abcdef0123456789abcdef01234567",
            constName: "AemiFormalSpec"
        )
        var budget = Budget(maxSteps: 100_000)
        let reader = try LeanOLeanReader(bytes: bytes, budget: &budget)
        #expect(reader.header.version == 2)
        #expect(reader.header.usesGMP)
        #expect(reader.header.leanVersion == "4.21.0")
        #expect(reader.header.gitHash == "0123456789abcdef0123456789abcdef01234567")

        let summary = try reader.inspectModule(budget: &budget)
        #expect(!summary.isModule)
        #expect(summary.imports.isEmpty)
        #expect(summary.constNames == ["AemiFormalSpec"])
        #expect(summary.constantCount == 1)
    }

    @Test("decodes ConstantInfo DefinitionVal from binary .olean and type-checks through LeanChecker")
    func decodesAndTypeChecksOLeanDefinition() throws {
        let baseAddr: UInt64 = 0x0000_0020_0000_0000
        var buf = [UInt8](repeating: 0, count: 96)
        for (i, b) in [UInt8(0x6F), 0x6C, 0x65, 0x61, 0x6E, 2, 1].enumerated() { buf[i] = b }
        for (i, b) in "4.21.0".utf8.enumerated() { buf[7 + i] = b }
        for s in 0 ..< 8 { buf[80 + s] = UInt8((baseAddr >> (s * 8)) & 0xFF) }

        func emitString(_ s: String) -> UInt64 {
            let off = buf.count
            let utf8 = Array(s.utf8) + [0]
            buf.append(contentsOf: [0, 0, 0, 0, 0, 0, 0, LeanOLeanReader.stringTag])
            Self.appendUInt64LE(UInt64(utf8.count), to: &buf)
            Self.appendUInt64LE(UInt64(utf8.count), to: &buf)
            Self.appendUInt64LE(UInt64(s.unicodeScalars.count), to: &buf)
            buf.append(contentsOf: utf8)
            Self.pad8(&buf)
            return baseAddr + UInt64(off)
        }
        func emitCtor(tag: UInt8, fields: [UInt64], scalars: [UInt8] = []) -> UInt64 {
            let off = buf.count
            let rawSize = 8 + fields.count * 8 + scalars.count
            buf.append(contentsOf: [0, 0, 0, 0])
            Self.appendUInt16LE(UInt16(rawSize), to: &buf)
            buf.append(contentsOf: [UInt8(fields.count), tag])
            for f in fields { Self.appendUInt64LE(f, to: &buf) }
            buf.append(contentsOf: scalars)
            Self.pad8(&buf)
            return baseAddr + UInt64(off)
        }
        func emitArray(_ elems: [UInt64]) -> UInt64 {
            let off = buf.count
            buf.append(contentsOf: [0, 0, 0, 0, 0, 0, 0, LeanOLeanReader.arrayTag])
            Self.appendUInt64LE(UInt64(elems.count), to: &buf)
            Self.appendUInt64LE(UInt64(elems.count), to: &buf)
            for e in elems { Self.appendUInt64LE(e, to: &buf) }
            return baseAddr + UInt64(off)
        }
        let nilScalar: UInt64 = 1  // unboxed scalar 0
        let zeroScalar: UInt64 = 1  // Nat 0
        let oneScalar: UInt64 = 3  // Nat 1
        let nameU = emitCtor(tag: 1, fields: [nilScalar, emitString("u")], scalars: [UInt8](repeating: 0, count: 8))
        let nameA = emitCtor(tag: 1, fields: [nilScalar, emitString("A")], scalars: [UInt8](repeating: 0, count: 8))
        let nameX = emitCtor(tag: 1, fields: [nilScalar, emitString("x")], scalars: [UInt8](repeating: 0, count: 8))
        let nameId = emitCtor(tag: 1, fields: [nilScalar, emitString("id")], scalars: [UInt8](repeating: 0, count: 8))

        // Level.param u (tag 4)
        let lvlU = emitCtor(tag: 4, fields: [nameU], scalars: [UInt8](repeating: 0, count: 8))
        // Expr.sort u (tag 3), bvar 0 (tag 0), bvar 1 (tag 0)
        let sortU = emitCtor(tag: 3, fields: [lvlU], scalars: [UInt8](repeating: 0, count: 8))
        let bvar0 = emitCtor(tag: 0, fields: [zeroScalar], scalars: [UInt8](repeating: 0, count: 8))
        let bvar1 = emitCtor(tag: 0, fields: [oneScalar], scalars: [UInt8](repeating: 0, count: 8))
        // type = forall (A : Sort u) (x : A), A
        let innerForall = emitCtor(tag: 7, fields: [nameX, bvar0, bvar1], scalars: [UInt8](repeating: 0, count: 9))
        let idType = emitCtor(tag: 7, fields: [nameA, sortU, innerForall], scalars: [UInt8](repeating: 0, count: 9))
        // value = fun (A : Sort u) (x : A) => x
        let innerLam = emitCtor(tag: 6, fields: [nameX, bvar0, bvar0], scalars: [UInt8](repeating: 0, count: 9))
        let idVal = emitCtor(tag: 6, fields: [nameA, sortU, innerLam], scalars: [UInt8](repeating: 0, count: 9))

        let levelParams = emitCtor(tag: 1, fields: [nameU, nilScalar])
        let constVal = emitCtor(tag: 0, fields: [nameId, levelParams, idType])
        let defnVal = emitCtor(tag: 0, fields: [constVal, idVal, nilScalar, nilScalar])
        let constInfo = emitCtor(tag: 1, fields: [defnVal])  // ConstantInfo.defnInfo = tag 1

        let emptyArr = emitArray([])
        let namesArr = emitArray([nameId])
        let constsArr = emitArray([constInfo])
        let rootPtr = emitCtor(tag: 0, fields: [emptyArr, namesArr, constsArr, emptyArr, emptyArr], scalars: [0])
        for s in 0 ..< 8 { buf[88 + s] = UInt8((rootPtr >> (s * 8)) & 0xFF) }

        var budget = Budget(maxSteps: 100_000)
        let env = try LeanExportParser.parse(bytes: buf, budget: &budget)
        var checker = LeanChecker(env: env, budget: budget)
        let report = try checker.checkAll()
        #expect(report.checkedDeclarations == 1)

        let loaded = try LeanOLeanLoader.loadWithImports(
            rootName: "IdMod",
            rootBytes: buf,
            resolveImport: { mod throws(LeanError) in
                throw .parseError(line: 0, message: "unexpected import \(mod)")
            },
            budget: &budget
        )
        #expect(loaded.loadedModules == ["IdMod"])
        #expect(loaded.targetDeclarationRange == 0 ..< 1)
        #expect(LeanOLeanLoader.relativePath(for: "Init.Data.Nat.Basic") == "Init/Data/Nat/Basic.olean")
    }

    @Test("rejects hostile/truncated olean files and out-of-bounds relocations")
    func rejectsMalformedOLean() {
        var budget = Budget(maxSteps: 10_000)
        #expect(throws: LeanError.self) {
            _ = try LeanOLeanReader(bytes: [0x6F, 0x6C, 0x65, 0x61, 0x6E], budget: &budget)
        }
        var bad = Self.buildSyntheticOLean(leanVersion: "4.21.0", gitHash: "abc", constName: "X")
        bad[88] = 0xFE  // unaligned/out-of-bounds root pointer
        bad[89] = 0xFF
        #expect(throws: LeanError.self) {
            _ = try LeanOLeanReader(bytes: bad, budget: &budget)
        }
    }
}
