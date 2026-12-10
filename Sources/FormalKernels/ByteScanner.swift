internal import CFormalKernels

/// Safe Swift facade over C11 NEON / AVX2 / scalar byte-scanning and SwissTable group-match kernels.
///
/// Primary entry points borrow zero-copy `Span<UInt8>` (ADR-0010); `[UInt8]` overloads forward via `.span`.
public enum ByteScanner {
    public enum Backend: String, Hashable, Sendable {
        case scalar
        case neon
        case avx2
    }

    public enum ScanMode: Sendable {
        case simd
        case scalar
    }

    public enum SpanKind: Sendable {
        case whitespace
        case identifier
    }

    /// Reports which SIMD backend is compiled and active on the current architecture.
    public static var activeBackend: Backend {
        switch af_active_simd_backend() {
            case 1: .neon
            case 2: .avx2
            default: .scalar
        }
    }

    /// Computes 0-based byte offsets of every line start in a borrowed `Span<UInt8>` (always starting with `0`).
    public static func lineStarts(in bytes: Span<UInt8>, mode: ScanMode = .simd) -> [Int] {
        lineStartsSpan(bytes, mode: mode)
    }

    /// Computes 0-based byte offsets of every line start in `bytes`.
    public static func lineStarts(in bytes: [UInt8], mode: ScanMode = .simd) -> [Int] {
        // SAFETY: `buf` is valid for the closure; `buf.span` is `~Escapable` and back-deployed to macOS 10.14.4+.
        bytes.withUnsafeBufferPointer { buf in
            lineStartsSpan(unsafe buf.span, mode: mode)
        }
    }

    private static func lineStartsSpan(_ bytes: Span<UInt8>, mode: ScanMode) -> [Int] {
        guard !bytes.isEmpty else { return [0] }
        let totalNewlines = bytes.withUnsafeBufferPointer { buf in
            // SAFETY: Passing `nil` output buffer with capacity 0 counts newlines without writing.
            mode == .scalar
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
                if mode == .scalar {
                    _ = unsafe af_find_newlines_scalar(inBuf.baseAddress, inBuf.count, dest, totalNewlines)
                } else {
                    _ = unsafe af_find_newlines(inBuf.baseAddress, inBuf.count, dest, totalNewlines)
                }
            }
        }
        return starts
    }

    /// Advances past whitespace or identifier bytes starting at `start` in a borrowed `Span<UInt8>`.
    public static func scan(
        _ kind: SpanKind,
        in bytes: Span<UInt8>,
        from start: Int,
        mode: ScanMode = .simd
    ) -> Int {
        scanSpan(kind, in: bytes, from: start, mode: mode)
    }

    /// Advances past whitespace or identifier bytes starting at `start` in `bytes`.
    public static func scan(
        _ kind: SpanKind,
        in bytes: [UInt8],
        from start: Int,
        mode: ScanMode = .simd
    ) -> Int {
        // SAFETY: `buf` is valid for the closure; `buf.span` is `~Escapable`.
        bytes.withUnsafeBufferPointer { buf in
            scanSpan(kind, in: unsafe buf.span, from: start, mode: mode)
        }
    }

    private static func scanSpan(_ kind: SpanKind, in bytes: Span<UInt8>, from start: Int, mode: ScanMode) -> Int {
        guard start >= 0, start < bytes.count else { return min(max(0, start), bytes.count) }
        return bytes.withUnsafeBufferPointer { buf in
            // SAFETY: `buf.baseAddress` is valid for `buf.count` bytes and `start < buf.count`.
            switch (kind, mode) {
                case (.whitespace, .simd): Int(unsafe af_skip_ws(buf.baseAddress, buf.count, start))
                case (.whitespace, .scalar): Int(unsafe af_skip_ws_scalar(buf.baseAddress, buf.count, start))
                case (.identifier, .simd): Int(unsafe af_scan_ident(buf.baseAddress, buf.count, start))
                case (.identifier, .scalar): Int(unsafe af_scan_ident_scalar(buf.baseAddress, buf.count, start))
            }
        }
    }

    /// Skips ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`) starting at `start`.
    public static func skipWhitespace(in bytes: [UInt8], from start: Int) -> Int {
        scan(.whitespace, in: bytes, from: start, mode: .simd)
    }

    /// Advances past ASCII identifier continuation bytes (`[A-Za-z0-9_]`) starting at `start`.
    public static func scanIdentifier(in bytes: [UInt8], from start: Int) -> Int {
        scan(.identifier, in: bytes, from: start, mode: .simd)
    }

    /// Matches `tag` across 16 contiguous control bytes starting at `offset` in `ctrl`.
    public static func matchControlGroup(
        in ctrl: [UInt8],
        at offset: Int,
        tag: UInt8,
        mode: ScanMode = .simd
    ) -> UInt16 {
        guard offset >= 0, offset + 16 <= ctrl.count else { return 0 }
        return ctrl.withUnsafeBufferPointer { buf in
            guard let base = buf.baseAddress else { return 0 }
            // SAFETY: `offset >= 0 && offset + 16 <= buf.count` guarantees 16 readable bytes.
            let ptr = unsafe base.advanced(by: offset)
            return mode == .scalar ? unsafe af_match_ctrl16_scalar(ptr, tag) : unsafe af_match_ctrl16(ptr, tag)
        }
    }
}
