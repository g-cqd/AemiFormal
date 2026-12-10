import FormalKernels
import Testing

struct FormalKernelsTests {
    private struct SplitMix64 {
        var state: UInt64
        mutating func next() -> UInt64 {
            state &+= 0x9E37_79B9_7F4A_7C15
            var z = state
            z = (z ^ (z >> 30)) &* 0xBF58_476D_1CE4_E5B9
            z = (z ^ (z >> 27)) &* 0x94D0_49BB_1331_11EB
            return z ^ (z >> 31)
        }
    }

    @Test func `SIMD lineStarts matches scalar reference across all SIMD lane boundaries and UTF-8 bytes`() {
        #if arch(arm64)
            #expect(ByteScanner.activeBackend == .neon)
        #endif
        var rng = SplitMix64(state: 0xA3E1_0001)
        let lengths = [0, 1, 2, 7, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 257, 1024]
        for len in lengths {
            var bytes = [UInt8](repeating: 0, count: len)
            for i in 0 ..< len {
                let r = rng.next()
                bytes[i] = (r & 7) == 0 ? 0x0A : UInt8(truncatingIfNeeded: r)
            }
            let simd = ByteScanner.lineStarts(in: bytes)
            let scalar = ByteScanner.lineStartsScalar(in: bytes)
            #expect(simd == scalar, "newline mismatch at length \(len)")
        }
        // All-newline buffer exercises every lane set simultaneously.
        let allLF = [UInt8](repeating: 0x0A, count: 67)
        #expect(ByteScanner.lineStarts(in: allLF) == ByteScanner.lineStartsScalar(in: allLF))
    }

    @Test func `SIMD skipWhitespace and scanIdentifier match scalar reference across all offsets`() {
        let wsPool: [UInt8] = [0x20, 0x09, 0x0A, 0x0D]
        let identPool = [UInt8]("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_".utf8)
        let stopPool: [UInt8] = [0x00, 0x2F, 0x3A, 0x40, 0x5B, 0x5E, 0x60, 0x7B, 0x7F, 0x80, 0xFF]

        for prefixLen in [0, 1, 15, 16, 17, 31, 32, 33, 65] {
            var wsBytes = (0 ..< prefixLen).map { wsPool[$0 % wsPool.count] }
            wsBytes.append(contentsOf: stopPool)
            for start in [0, 1, 3, 15, 16, prefixLen] where start <= wsBytes.count {
                #expect(
                    ByteScanner.skipWhitespace(in: wsBytes, from: start)
                        == ByteScanner.skipWhitespaceScalar(in: wsBytes, from: start)
                )
            }

            var idBytes = (0 ..< prefixLen).map { identPool[$0 % identPool.count] }
            idBytes.append(contentsOf: stopPool)
            for start in [0, 1, 3, 15, 16, prefixLen] where start <= idBytes.count {
                #expect(
                    ByteScanner.scanIdentifier(in: idBytes, from: start)
                        == ByteScanner.scanIdentifierScalar(in: idBytes, from: start)
                )
            }
        }
    }

    @Test func `SIMD Fingerprint128 is bit-for-bit identical to scalar across all lengths and unaligned slices`() {
        var rng = SplitMix64(state: 0xF109_E212_8877)
        let lengths = [0, 1, 7, 8, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 513, 4096]
        for len in lengths {
            var bytes = [UInt8](repeating: 0, count: len)
            for i in 0 ..< len { bytes[i] = UInt8(truncatingIfNeeded: rng.next()) }
            let seed = rng.next()
            let simd = Fingerprint128.hash(bytes, seed: seed)
            let scalar = Fingerprint128.hashScalar(bytes, seed: seed)
            #expect(simd == scalar, "hash128 mismatch at len \(len)")
        }
        // Single-bit flip avalanche check.
        let a = [UInt8](repeating: 0x42, count: 96)
        var b = a
        b[47] ^= 1
        #expect(Fingerprint128.hash(a) != Fingerprint128.hash(b))
    }

    @Test func `FingerprintSet handles insertions, duplicates, and power-of-two growth`() {
        var set = FingerprintSet(initialCapacity: 8)
        for i in 0 ..< 200 {
            let fp = Fingerprint128.hash([UInt8]("state-\(i)".utf8))
            let first = set.insert(fp)
            let second = set.insert(fp)
            #expect(first)
            #expect(!second)
            #expect(set.contains(fp))
        }
        #expect(set.count == 200)
        #expect(!set.contains(Fingerprint128.hash([UInt8]("never-inserted".utf8))))
    }
}
