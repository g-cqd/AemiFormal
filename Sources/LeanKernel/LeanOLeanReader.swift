public import FormalSupport

/// Safe, bounds-checked, strictly iterative reader for Lean 4 binary `.olean` / `.ir` files
/// (Roadmap 0044; matches Lean 4.21 `src/library/module.cpp` and `src/runtime/compact.cpp`).
public struct LeanOLeanReader: Sendable {
    public static let headerByteCount = 88
    public static let maxCtorTag: UInt8 = 243
    public static let arrayTag: UInt8 = 246
    public static let scalarArrayTag: UInt8 = 248
    public static let stringTag: UInt8 = 249

    public struct Header: Equatable, Sendable {
        public let version: UInt8
        public let flags: UInt8
        public let usesGMP: Bool
        public let leanVersion: String
        public let gitHash: String
        public let baseAddress: UInt64
        public let rootOffset: Int
        public let fileByteCount: Int
    }

    public enum Value: Equatable, Sendable {
        case scalar(UInt64)
        case object(offset: Int)
    }

    public struct CtorObject: Equatable, Sendable {
        public let tag: UInt8
        public let fields: [Value]
        public let scalarBytes: [UInt8]
    }

    public struct ModuleSummary: Equatable, Sendable {
        public let header: Header
        public let isModule: Bool
        public let imports: [String]
        public let constNames: [String]
        public let constantCount: Int
        public let extraConstCount: Int
        public let extensionEntryCount: Int
    }

    public let bytes: [UInt8]
    public let header: Header

    public init(bytes: [UInt8], budget: inout Budget) throws(LeanError) {
        do { try budget.checkBytes(bytes.count, operation: "LeanOLeanReader.init") } catch { throw .limit(error) }
        guard bytes.count >= Self.headerByteCount + 8 else {
            throw .parseError(line: 0, message: "olean file shorter than 96-byte header + root pointer")
        }
        guard bytes[0] == 0x6F, bytes[1] == 0x6C, bytes[2] == 0x65, bytes[3] == 0x61, bytes[4] == 0x6E else {
            throw .parseError(line: 0, message: "invalid olean magic bytes")
        }
        let version = bytes[5]
        guard version == 2 else {
            throw .parseError(line: 0, message: "unsupported olean header version \(version) (expected 2)")
        }
        let flags = bytes[6]
        let leanVersion = Self.readFixedASCII(bytes, start: 7, length: 33)
        let gitHash = Self.readFixedASCII(bytes, start: 40, length: 40)
        let baseAddress = Self.readUInt64LE(bytes, at: 80)
        let rootWord = Self.readUInt64LE(bytes, at: 88)
        let rootOffset = try Self.relocatePointer(rootWord, baseAddress: baseAddress, fileCount: bytes.count)

        self.bytes = bytes
        self.header = Header(
            version: version,
            flags: flags,
            usesGMP: (flags & 1) != 0,
            leanVersion: leanVersion,
            gitHash: gitHash,
            baseAddress: baseAddress,
            rootOffset: rootOffset,
            fileByteCount: bytes.count
        )
    }

    public func readCtor(at offset: Int, budget: inout Budget) throws(LeanError) -> CtorObject {
        do { try budget.consumeSteps(operation: "LeanOLeanReader.readCtor") } catch { throw .limit(error) }
        guard offset >= Self.headerByteCount + 8, offset + 8 <= bytes.count, (offset & 7) == 0 else {
            throw .parseError(line: 0, message: "invalid ctor object offset \(offset)")
        }
        let csSize = Int(Self.readUInt16LE(bytes, at: offset + 4))
        let numObjs = Int(bytes[offset + 6])
        let tag = bytes[offset + 7]
        guard tag <= Self.maxCtorTag else {
            throw .parseError(line: 0, message: "expected constructor tag <= 243, found \(tag)")
        }
        let objBytesEnd = offset + 8 + numObjs * 8
        let totalEnd = offset + max(csSize, 8 + numObjs * 8)
        guard objBytesEnd <= bytes.count, totalEnd <= bytes.count else {
            throw .parseError(line: 0, message: "constructor object at \(offset) extends past EOF")
        }
        var fields: [Value] = []
        fields.reserveCapacity(numObjs)
        for i in 0 ..< numObjs {
            let word = Self.readUInt64LE(bytes, at: offset + 8 + i * 8)
            fields.append(try decodeValue(word))
        }
        let scalars = totalEnd > objBytesEnd ? Array(bytes[objBytesEnd ..< totalEnd]) : []
        return CtorObject(tag: tag, fields: fields, scalarBytes: scalars)
    }

    public func readArray(at offset: Int, budget: inout Budget) throws(LeanError) -> [Value] {
        do { try budget.consumeSteps(operation: "LeanOLeanReader.readArray") } catch { throw .limit(error) }
        guard offset >= Self.headerByteCount + 8, offset + 24 <= bytes.count, (offset & 7) == 0 else {
            throw .parseError(line: 0, message: "invalid array object offset \(offset)")
        }
        guard bytes[offset + 7] == Self.arrayTag else {
            throw .parseError(line: 0, message: "expected LeanArray tag 246, found \(bytes[offset + 7])")
        }
        let rawSize = Self.readUInt64LE(bytes, at: offset + 8)
        guard rawSize <= UInt64(bytes.count / 8), let count = Int(exactly: rawSize) else {
            throw .parseError(line: 0, message: "array size \(rawSize) exceeds file bounds")
        }
        let dataStart = offset + 24
        guard dataStart + count * 8 <= bytes.count else {
            throw .parseError(line: 0, message: "array data at \(offset) extends past EOF")
        }
        var out: [Value] = []
        out.reserveCapacity(count)
        for i in 0 ..< count {
            out.append(try decodeValue(Self.readUInt64LE(bytes, at: dataStart + i * 8)))
        }
        return out
    }

    public func readString(at offset: Int, budget: inout Budget) throws(LeanError) -> String {
        do { try budget.consumeSteps(operation: "LeanOLeanReader.readString") } catch { throw .limit(error) }
        guard offset >= Self.headerByteCount + 8, offset + 32 <= bytes.count, (offset & 7) == 0 else {
            throw .parseError(line: 0, message: "invalid string object offset \(offset)")
        }
        guard bytes[offset + 7] == Self.stringTag else {
            throw .parseError(line: 0, message: "expected LeanString tag 249, found \(bytes[offset + 7])")
        }
        let rawSize = Self.readUInt64LE(bytes, at: offset + 8)
        guard rawSize >= 1, rawSize <= UInt64(bytes.count), let byteLen = Int(exactly: rawSize) else {
            throw .parseError(line: 0, message: "invalid string size \(rawSize)")
        }
        let dataStart = offset + 32
        guard dataStart + byteLen <= bytes.count else {
            throw .parseError(line: 0, message: "string bytes at \(offset) extend past EOF")
        }
        let strLen = bytes[dataStart + byteLen - 1] == 0 ? byteLen - 1 : byteLen
        return String(decoding: bytes[dataStart ..< (dataStart + strLen)], as: UTF8.self)
    }

    private func decodeValue(_ word: UInt64) throws(LeanError) -> Value {
        if (word & 1) == 1 { return .scalar(word >> 1) }
        return .object(offset: try Self.relocatePointer(word, baseAddress: header.baseAddress, fileCount: bytes.count))
    }

    /// Verifies that an `.olean` object byte offset is 8-byte aligned and stays strictly within
    /// the post-header compacted region `[96, fileCount - 8]` without signed overflow.
    ///
    /// @fc:proof realizes smt2:isValidOLeanOffset
    /// @fc:spec requires: fileCount >= 0
    /// @fc:spec requires: fileCount <= 1_073_741_824
    /// @fc:spec ensures: implies(result, offset >= 96)
    /// @fc:spec ensures: implies(result, fileCount >= 8)
    /// @fc:spec ensures: implies(result, offset <= fileCount - 8)
    /// @fc:spec ensures: implies(result, (offset & 7) == 0)
    static func isValidOLeanOffset(_ offset: Int, fileCount: Int) -> Bool {
        offset >= 96 && fileCount >= 8 && offset <= fileCount - 8 && (offset & 7) == 0
    }

    static func relocatePointer(_ word: UInt64, baseAddress: UInt64, fileCount: Int) throws(LeanError) -> Int {
        guard word >= baseAddress else {
            throw .parseError(line: 0, message: "olean pointer below base address")
        }
        let delta = word - baseAddress
        guard let offset = Int(exactly: delta), isValidOLeanOffset(offset, fileCount: fileCount)
        else { throw .parseError(line: 0, message: "olean pointer offset out of bounds or unaligned") }
        return offset
    }

    private static func readFixedASCII(_ bytes: [UInt8], start: Int, length: Int) -> String {
        var end = start
        while end < start + length && bytes[end] != 0 { end += 1 }
        return String(decoding: bytes[start ..< end], as: UTF8.self)
    }

    private static func readUInt16LE(_ bytes: [UInt8], at i: Int) -> UInt16 {
        UInt16(bytes[i]) | (UInt16(bytes[i + 1]) << 8)
    }

    static func readUInt64LE(_ bytes: [UInt8], at i: Int) -> UInt64 {
        var out: UInt64 = 0
        for shift in 0 ..< 8 { out |= UInt64(bytes[i + shift]) << (shift * 8) }
        return out
    }
}
