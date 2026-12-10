internal import CFormalKernels

/// Safe Swift facade over C11 NEON / AVX2 / scalar byte-scanning kernels.
///
/// Every `unsafe` buffer handoff is confined here behind safe `[UInt8]` entry points with explicit
/// length bounds and differential SIMD-vs-scalar test coverage.
public enum ByteScanner {
    public enum Backend: String, Hashable, Sendable {
        case scalar
        case neon
        case avx2
    }

    /// Reports which SIMD backend is compiled and active on the current architecture.
    public static var activeBackend: Backend {
        switch af_active_simd_backend() {
            case 1: .neon
            case 2: .avx2
            default: .scalar
        }
    }

    /// Computes 0-based byte offsets of every line start in `bytes` (always starting with `0`).
    public static func lineStarts(in bytes: [UInt8]) -> [Int] {
        scanLineStarts(in: bytes, scalarOnly: false)
    }

    /// Scalar reference implementation of ``lineStarts(in:)`` for differential parity tests and benchmarks.
    public static func lineStartsScalar(in bytes: [UInt8]) -> [Int] {
        scanLineStarts(in: bytes, scalarOnly: true)
    }

    /// Skips ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`) starting at `start`.
    public static func skipWhitespace(in bytes: [UInt8], from start: Int) -> Int {
        guard start >= 0, start < bytes.count else { return min(max(0, start), bytes.count) }
        return bytes.withUnsafeBufferPointer { buf in
            // SAFETY: `buf.baseAddress` is valid for `buf.count` bytes and `start < buf.count`.
            Int(unsafe af_skip_ws(buf.baseAddress, buf.count, start))
        }
    }

    /// Scalar reference implementation of ``skipWhitespace(in:from:)``.
    public static func skipWhitespaceScalar(in bytes: [UInt8], from start: Int) -> Int {
        guard start >= 0, start < bytes.count else { return min(max(0, start), bytes.count) }
        return bytes.withUnsafeBufferPointer { buf in
            // SAFETY: `buf.baseAddress` is valid for `buf.count` bytes and `start < buf.count`.
            Int(unsafe af_skip_ws_scalar(buf.baseAddress, buf.count, start))
        }
    }

    /// Advances past ASCII identifier continuation bytes (`[A-Za-z0-9_]`) starting at `start`.
    public static func scanIdentifier(in bytes: [UInt8], from start: Int) -> Int {
        guard start >= 0, start < bytes.count else { return min(max(0, start), bytes.count) }
        return bytes.withUnsafeBufferPointer { buf in
            // SAFETY: `buf.baseAddress` is valid for `buf.count` bytes and `start < buf.count`.
            Int(unsafe af_scan_ident(buf.baseAddress, buf.count, start))
        }
    }

    /// Scalar reference implementation of ``scanIdentifier(in:from:)``.
    public static func scanIdentifierScalar(in bytes: [UInt8], from start: Int) -> Int {
        guard start >= 0, start < bytes.count else { return min(max(0, start), bytes.count) }
        return bytes.withUnsafeBufferPointer { buf in
            // SAFETY: `buf.baseAddress` is valid for `buf.count` bytes and `start < buf.count`.
            Int(unsafe af_scan_ident_scalar(buf.baseAddress, buf.count, start))
        }
    }

    private static func scanLineStarts(in bytes: [UInt8], scalarOnly: Bool) -> [Int] {
        guard !bytes.isEmpty else { return [0] }
        let totalNewlines = bytes.withUnsafeBufferPointer { buf in
            // SAFETY: Passing `nil` output buffer with capacity 0 counts newlines without writing.
            scalarOnly
                ? unsafe af_find_newlines_scalar(buf.baseAddress, buf.count, nil, 0)
                : unsafe af_find_newlines(buf.baseAddress, buf.count, nil, 0)
        }
        guard totalNewlines > 0 else { return [0] }
        var starts = [Int](repeating: 0, count: totalNewlines + 1)
        bytes.withUnsafeBufferPointer { inBuf in
            starts.withUnsafeMutableBufferPointer { outBuf in
                guard let outBase = outBuf.baseAddress else { return }
                // SAFETY: `outBase + 1` has capacity `totalNewlines`, matching pass 1's exact count.
                let dest = unsafe outBase.advanced(by: 1)
                if scalarOnly {
                    _ = unsafe af_find_newlines_scalar(inBuf.baseAddress, inBuf.count, dest, totalNewlines)
                } else {
                    _ = unsafe af_find_newlines(inBuf.baseAddress, inBuf.count, dest, totalNewlines)
                }
            }
        }
        return starts
    }
}
