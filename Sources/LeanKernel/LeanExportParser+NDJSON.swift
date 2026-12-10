internal import AemiJSONEngine
public import FormalSupport

extension LeanExportParser {
    static func isNDJSON(_ bytes: [UInt8]) -> Bool {
        var i = 0
        if bytes.count >= 3, bytes[0] == 0xEF, bytes[1] == 0xBB, bytes[2] == 0xBF { i = 3 }
        while i < bytes.count {
            let b = bytes[i]
            if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D {
                i += 1
                continue
            }
            return b == 0x7B  // '{'
        }
        return false
    }

    /// Streams NDJSON chunks from `readChunk` (returning `[]` on EOF), parsing ~256 KiB batches through
    /// `AemiJSON.withParsed` to keep peak I/O RAM O(1) while driving `AemiJSON`'s SIMD Stage-1 scanner.
    public static func parseNDJSONStream(
        readChunk: () throws(LeanError) -> [UInt8],
        budget: inout Budget
    ) throws(LeanError) -> LeanEnvironment {
        var state = ParseState()
        state.env.sealForChecking()
        var carry: [UInt8] = []
        var batchBuf: [UInt8] = []
        batchBuf.reserveCapacity(262_144)
        var totalBytes = 0
        var lineNo = 1

        while true {
            let chunk = try readChunk()
            if chunk.isEmpty { break }
            totalBytes += chunk.count
            do { try budget.checkBytes(totalBytes, operation: "LeanExportParser.parseNDJSONStream") } catch {
                throw .limit(error)
            }
            carry.append(contentsOf: chunk)
            if let lastNL = carry.lastIndex(of: 0x0A) {
                let splitEnd = lastNL + 1
                try parseNDJSONSliceRange(
                    carry,
                    range: 0 ..< splitEnd,
                    startLine: &lineNo,
                    batchBuf: &batchBuf,
                    state: &state,
                    budget: &budget
                )
                carry.removeFirst(splitEnd)
            }
        }
        if !carry.isEmpty {
            try parseNDJSONSliceRange(
                carry,
                range: 0 ..< carry.count,
                startLine: &lineNo,
                batchBuf: &batchBuf,
                state: &state,
                budget: &budget
            )
        }
        return state.env
    }

    /// Parses in-memory NDJSON bytes in ~256 KiB batched JSON arrays via `AemiJSONEngine` `RawSpan`.
    static func parseNDJSON(
        bytes: [UInt8],
        lineStarts: [Int],
        budget: inout Budget
    ) throws(LeanError) -> LeanEnvironment {
        var state = ParseState()
        state.env.sealForChecking()
        var batchBuf: [UInt8] = []
        batchBuf.reserveCapacity(min(bytes.count + 2, 262_144))
        var lineNo = 1
        var cursor = 0
        let batchTarget = 256 * 1024

        while cursor < bytes.count {
            var end = min(bytes.count, cursor + batchTarget)
            if end < bytes.count {
                while end < bytes.count && bytes[end] != 0x0A { end += 1 }
                if end < bytes.count { end += 1 }
            }
            try parseNDJSONSliceRange(
                bytes,
                range: cursor ..< end,
                startLine: &lineNo,
                batchBuf: &batchBuf,
                state: &state,
                budget: &budget
            )
            cursor = end
        }
        return state.env
    }

    private static func parseNDJSONSliceRange(
        _ bytes: [UInt8],
        range: Range<Int>,
        startLine: inout Int,
        batchBuf: inout [UInt8],
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        let start = range.lowerBound
        let end = range.upperBound
        var lineNumbers: [Int] = []
        lineNumbers.reserveCapacity(4096)
        batchBuf.removeAll(keepingCapacity: true)
        batchBuf.append(0x5B)  // '['

        var pos = start
        if pos == 0, end >= 3, bytes[0] == 0xEF, bytes[1] == 0xBB, bytes[2] == 0xBF { pos = 3 }
        var curLine = startLine
        var emittedAny = false

        while pos < end {
            var lineEnd = pos
            while lineEnd < end && bytes[lineEnd] != 0x0A { lineEnd += 1 }
            let nextPos = (lineEnd < end) ? (lineEnd + 1) : end

            var s = pos
            var e = lineEnd
            while s < e && (bytes[s] == 0x20 || bytes[s] == 0x09) { s += 1 }
            while e > s && (bytes[e - 1] == 0x0D || bytes[e - 1] == 0x20 || bytes[e - 1] == 0x09) { e -= 1 }
            if s < e {
                if emittedAny { batchBuf.append(0x2C) }  // ','
                batchBuf.append(contentsOf: bytes[s ..< e])
                lineNumbers.append(curLine)
                emittedAny = true
            }
            curLine += 1
            pos = nextPos
        }
        batchBuf.append(0x5D)  // ']'
        let initialLine = startLine
        startLine = curLine
        guard emittedAny else { return }

        let batchOutcome: Result<Void, LeanError>? = batchBuf.withUnsafeBytes { rawBuf in
            guard let base = rawBuf.baseAddress else { return .success(()) }
            let span = unsafe RawSpan(_unsafeBytes: UnsafeRawBufferPointer(start: base, count: batchBuf.count))
            do {
                return try AemiJSON.withParsed(span) { doc in
                    var failure: LeanError?
                    var idx = 0
                    doc.root.forEachElement { elem in
                        guard failure == nil else { return }
                        let ln = idx < lineNumbers.count ? lineNumbers[idx] : initialLine
                        idx += 1
                        do throws(LimitError) {
                            try budget.consumeSteps(operation: "LeanExportParser.parseNDJSON")
                        } catch {
                            failure = .limit(error)
                            return
                        }
                        do throws(LeanError) {
                            try parseNDJSONObject(elem, line: ln, state: &state, budget: &budget)
                        } catch {
                            failure = error
                        }
                    }
                    if let err = failure { return .failure(err) }
                    return .success(())
                }
            } catch {
                return nil  // Syntax error in batch: fall back to per-line parse for exact line number.
            }
        }
        if let outcome = batchOutcome {
            try outcome.get()
            return
        }
        try parseNDJSONLineByLineFallback(
            bytes,
            start: start,
            end: end,
            initialLine: initialLine,
            state: &state,
            budget: &budget
        )
    }

    private static func parseNDJSONLineByLineFallback(
        _ bytes: [UInt8],
        start: Int,
        end: Int,
        initialLine: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        var pos = start
        var curLine = initialLine
        let result: Result<Void, LeanError> = bytes.withUnsafeBytes { rawBuf in
            guard let base = rawBuf.baseAddress else { return .success(()) }
            while pos < end {
                var lineEnd = pos
                while lineEnd < end && bytes[lineEnd] != 0x0A { lineEnd += 1 }
                let nextPos = (lineEnd < end) ? (lineEnd + 1) : end
                var s = pos
                var e = lineEnd
                while s < e && (bytes[s] == 0x20 || bytes[s] == 0x09) { s += 1 }
                while e > s && (bytes[e - 1] == 0x0D || bytes[e - 1] == 0x20 || bytes[e - 1] == 0x09) { e -= 1 }
                if s < e {
                    let span = unsafe RawSpan(_unsafeBytes: UnsafeRawBufferPointer(start: base + s, count: e - s))
                    do {
                        let lineRes: Result<Void, LeanError> = try AemiJSON.withParsed(span) { doc in
                            do throws(LeanError) {
                                try parseNDJSONObject(doc.root, line: curLine, state: &state, budget: &budget)
                                return .success(())
                            } catch { return .failure(error) }
                        }
                        if case .failure(let err) = lineRes { return .failure(err) }
                    } catch {
                        return .failure(.parseError(line: curLine, message: "invalid NDJSON: \(error)"))
                    }
                }
                curLine += 1
                pos = nextPos
            }
            return .success(())
        }
        try result.get()
    }
}
