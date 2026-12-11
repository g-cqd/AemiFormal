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

    /// Streams NDJSON chunks from `readChunk` (returning `[]` on EOF) through `AemiJSONEngine`'s
    /// zero-copy, bounded ``JSONLinesReader`` (strict 1-value-per-line RFC 8259 validation, exact
    /// 1-based line numbers, O(1) memory).
    public static func parseNDJSONStream(
        readChunk: () throws(LeanError) -> [UInt8],
        budget: inout Budget
    ) throws(LeanError) -> LeanEnvironment {
        var state = ParseState()
        state.env.sealForChecking()
        var reader = JSONLinesReader(
            options: .strict,
            maxLineBytes: min(budget.maxBytes, 64 * 1024 * 1024),
            maxTotalBytes: budget.maxBytes
        )
        while true {
            let chunk = try readChunk()
            if chunk.isEmpty { break }
            do {
                try chunk.withUnsafeBytes { raw in
                    let span = unsafe RawSpan(_unsafeBytes: raw)
                    try reader.feed(span) { lineNo, json in
                        do throws(LimitError) {
                            try budget.consumeSteps(operation: "LeanExportParser.parseNDJSON")
                        } catch { throw LeanError.limit(error) }
                        try parseNDJSONObject(json, line: lineNo, state: &state, budget: &budget)
                    }
                }
            } catch {
                throw mapNDJSONError(error, budget: budget)
            }
        }
        do {
            try reader.finish { lineNo, json in
                do throws(LimitError) {
                    try budget.consumeSteps(operation: "LeanExportParser.parseNDJSON")
                } catch { throw LeanError.limit(error) }
                try parseNDJSONObject(json, line: lineNo, state: &state, budget: &budget)
            }
        } catch {
            throw mapNDJSONError(error, budget: budget)
        }
        return state.env
    }

    /// Parses in-memory NDJSON bytes via `AemiJSON.forEachJSONLine` (zero input copies, 256 KiB batches).
    static func parseNDJSON(
        bytes: [UInt8],
        lineStarts: [Int],
        budget: inout Budget
    ) throws(LeanError) -> LeanEnvironment {
        var state = ParseState()
        state.env.sealForChecking()
        do {
            try AemiJSON.forEachJSONLine(
                in: bytes,
                options: .strict,
                maxLineBytes: min(budget.maxBytes, 64 * 1024 * 1024),
                maxTotalBytes: budget.maxBytes
            ) { lineNo, json in
                do throws(LimitError) {
                    try budget.consumeSteps(operation: "LeanExportParser.parseNDJSON")
                } catch { throw LeanError.limit(error) }
                try parseNDJSONObject(json, line: lineNo, state: &state, budget: &budget)
            }
        } catch {
            throw mapNDJSONError(error, budget: budget)
        }
        return state.env
    }

    private static func mapNDJSONError(_ error: any Error, budget: Budget) -> LeanError {
        if let leanErr = error as? LeanError { return leanErr }
        if let lineErr = error as? JSONLineError {
            switch lineErr {
                case .syntax(let line, let jsonErr):
                    return .parseError(line: line, message: "invalid NDJSON: \(jsonErr)")
                case .lineTooLong(let line, let limit):
                    return .parseError(line: line, message: "NDJSON line exceeds \(limit) bytes")
                case .totalBytesExceeded(let limit):
                    return .limit(LimitError(kind: .bytes, limit: limit, operation: "LeanExportParser.parseNDJSON"))
            }
        }
        return .parseError(line: 0, message: "invalid NDJSON: \(error)")
    }
}
