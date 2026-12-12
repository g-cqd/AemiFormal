internal import FormalKernels
public import FormalSupport
internal import Foundation

/// Versioned binary container with per-section CRC32C integrity, header 128-bit seal, atomic file
/// replacement, and partial-corruption recovery (Roadmap 0041).
public enum FormalContainer {
    public static let magic: [UInt8] = [0x41, 0x46, 0x53, 0x54]  // "AFST"
    public static let currentVersion: UInt32 = 1

    /// Computes IEEE Castagnoli CRC32C (polynomial `0x82F63B78`) iteratively over `bytes`.
    public static func crc32c(_ bytes: [UInt8], start: Int = 0, count: Int? = nil) -> UInt32 {
        let len = count ?? (bytes.count - start)
        guard start >= 0, len >= 0, start + len <= bytes.count else { return 0 }
        var crc: UInt32 = 0xFFFF_FFFF
        for i in start ..< (start + len) {
            crc ^= UInt32(bytes[i])
            for _ in 0 ..< 8 {
                let mask = UInt32(bitPattern: -Int32(crc & 1))
                crc = (crc >> 1) ^ (0x82F6_3B78 & mask)
            }
        }
        return ~crc
    }

    /// Encodes `sections` into a self-verifying binary container.
    public static func encode(_ sections: [FormalContainerSection]) -> [UInt8] {
        var dirSize = 0
        for s in sections { dirSize += 32 + s.name.utf8.count }
        let payloadBase = 32 + dirSize

        var out: [UInt8] = []
        out.reserveCapacity(payloadBase + sections.reduce(0) { $0 + $1.payload.count })
        out.append(contentsOf: repeatElement(UInt8(0), count: 32))

        var curOffset = UInt64(payloadBase)
        for s in sections {
            let nameBytes = Array(s.name.utf8)
            let pCRC = crc32c(s.payload)
            var entry: [UInt8] = []
            entry.reserveCapacity(32 + nameBytes.count)
            appendU32(s.kind, to: &entry)
            appendU32(UInt32(nameBytes.count), to: &entry)
            appendU64(curOffset, to: &entry)
            appendU64(UInt64(s.payload.count), to: &entry)
            appendU32(pCRC, to: &entry)
            let entryCRC = crc32c(entry) ^ crc32c(nameBytes)
            appendU32(entryCRC, to: &entry)
            entry.append(contentsOf: nameBytes)
            out.append(contentsOf: entry)
            curOffset &+= UInt64(s.payload.count)
        }
        for s in sections { out.append(contentsOf: s.payload) }

        var headerPrefix: [UInt8] = []
        headerPrefix.append(contentsOf: magic)
        appendU32(currentVersion, to: &headerPrefix)
        appendU32(UInt32(sections.count), to: &headerPrefix)
        let hCRC = crc32c(headerPrefix)
        let bodySeal = Fingerprint128.hash(Array(out[32...]))

        var header: [UInt8] = []
        header.reserveCapacity(32)
        header.append(contentsOf: headerPrefix)
        appendU32(hCRC, to: &header)
        appendU64(bodySeal.lo, to: &header)
        appendU64(bodySeal.hi, to: &header)
        for i in 0 ..< 32 { out[i] = header[i] }
        return out
    }

    /// Decodes a container strictly, failing with a typed `FormalStoreError` if ANY byte is corrupt.
    public static func decodeStrict(_ bytes: [UInt8], budget: inout Budget) throws(FormalStoreError)
        -> [FormalContainerSection]
    {
        let rec = try decodeRecovering(bytes, budget: &budget)
        if !rec.damagedSections.isEmpty {
            throw .corruptSection(name: rec.damagedSections[0], expectedCRC: 0, actualCRC: 0)
        }
        guard rec.headerSealValid else { throw .corruptHeader }
        return rec.intactSections
    }

    /// Decodes a container with per-section recovery: loads all intact sections and names any damaged ones.
    /// Never traps on any byte sequence (including single-byte flips at every offset).
    public static func decodeRecovering(_ bytes: [UInt8], budget: inout Budget) throws(FormalStoreError)
        -> FormalContainerRecovery
    {
        guard bytes.count >= 32 else { throw .truncated(expected: 32, actual: bytes.count) }
        guard bytes[0] == magic[0], bytes[1] == magic[1], bytes[2] == magic[2], bytes[3] == magic[3] else {
            throw .invalidMagic
        }
        let version = readU32(bytes, at: 4)
        guard version == currentVersion else { throw .unsupportedVersion(version) }
        let sectionCount = Int(readU32(bytes, at: 8))
        let storedHCRC = readU32(bytes, at: 12)
        guard crc32c(bytes, start: 0, count: 12) == storedHCRC else { throw .corruptHeader }
        let storedSeal = Fingerprint128(lo: readU64(bytes, at: 16), hi: readU64(bytes, at: 24))
        let computedSeal = Fingerprint128.hash(Array(bytes[32...]))
        let headerSealValid = (storedSeal == computedSeal)

        var cursor = 32
        var intact: [FormalContainerSection] = []
        var damaged: [String] = []

        for idx in 0 ..< sectionCount {
            do { try budget.consumeSteps(operation: "FormalContainer.decode") } catch { throw .limit(error) }
            guard cursor + 32 <= bytes.count else {
                damaged.append("section#\(idx)(truncated-dir)")
                break
            }
            let kind = readU32(bytes, at: cursor)
            let nameLenU32 = readU32(bytes, at: cursor + 4)
            let payloadOffU64 = readU64(bytes, at: cursor + 8)
            let payloadLenU64 = readU64(bytes, at: cursor + 16)
            let expectedPCRC = readU32(bytes, at: cursor + 24)
            let expectedECRC = readU32(bytes, at: cursor + 28)
            guard let nameLen = Int(exactly: nameLenU32), nameLen >= 0, nameLen <= bytes.count - (cursor + 32) else {
                damaged.append("section#\(idx)(corrupt-name)")
                break
            }
            let nameStart = cursor + 32
            let nameBytes = Array(bytes[nameStart ..< (nameStart + nameLen)])
            let name = String(decoding: nameBytes, as: UTF8.self)
            let actualECRC = crc32c(bytes, start: cursor, count: 28) ^ crc32c(nameBytes)
            cursor = nameStart + nameLen
            guard actualECRC == expectedECRC else {
                damaged.append(name.isEmpty ? "section#\(idx)" : name)
                continue
            }
            guard let payloadOff = Int(exactly: payloadOffU64), let payloadLen = Int(exactly: payloadLenU64),
                payloadOff >= 32, payloadLen >= 0, payloadOff <= bytes.count, payloadLen <= bytes.count - payloadOff
            else {
                damaged.append(name)
                continue
            }
            let actualPCRC = crc32c(bytes, start: payloadOff, count: payloadLen)
            guard actualPCRC == expectedPCRC else {
                damaged.append(name)
                continue
            }
            intact.append(
                FormalContainerSection(
                    kind: kind,
                    name: name,
                    payload: Array(bytes[payloadOff ..< (payloadOff + payloadLen)])
                )
            )
        }
        return FormalContainerRecovery(
            version: version,
            intactSections: intact,
            damagedSections: damaged,
            headerSealValid: headerSealValid
        )
    }

    /// Atomically writes `sections` to `path` via a sibling temp file + replacement.
    public static func writeAtomically(_ sections: [FormalContainerSection], to path: String) throws(FormalStoreError) {
        let data = Data(encode(sections))
        let dstURL = URL(fileURLWithPath: path)
        let tmpURL = dstURL.deletingLastPathComponent()
            .appendingPathComponent(".\(dstURL.lastPathComponent).tmp.\(UUID().uuidString)")
        do {
            try data.write(to: tmpURL, options: [.atomic])
            if FileManager.default.fileExists(atPath: dstURL.path) {
                _ = try FileManager.default.replaceItemAt(dstURL, withItemAt: tmpURL)
            } else {
                try FileManager.default.moveItem(at: tmpURL, to: dstURL)
            }
        } catch {
            try? FileManager.default.removeItem(at: tmpURL)
            throw .ioError("\(error)")
        }
    }

    private static func appendU32(_ v: UInt32, to out: inout [UInt8]) {
        out.append(UInt8(truncatingIfNeeded: v))
        out.append(UInt8(truncatingIfNeeded: v >> 8))
        out.append(UInt8(truncatingIfNeeded: v >> 16))
        out.append(UInt8(truncatingIfNeeded: v >> 24))
    }

    private static func appendU64(_ v: UInt64, to out: inout [UInt8]) {
        appendU32(UInt32(truncatingIfNeeded: v), to: &out)
        appendU32(UInt32(truncatingIfNeeded: v >> 32), to: &out)
    }

    private static func readU32(_ b: [UInt8], at i: Int) -> UInt32 {
        UInt32(b[i]) | (UInt32(b[i + 1]) << 8) | (UInt32(b[i + 2]) << 16) | (UInt32(b[i + 3]) << 24)
    }

    private static func readU64(_ b: [UInt8], at i: Int) -> UInt64 {
        UInt64(readU32(b, at: i)) | (UInt64(readU32(b, at: i + 4)) << 32)
    }
}
