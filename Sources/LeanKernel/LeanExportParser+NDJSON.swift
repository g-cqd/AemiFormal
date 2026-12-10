internal import AemiJSONEngine
internal import FormalSupport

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

    /// Parses Lean 4 Export v3.0 / v3.1 NDJSON using `AemiJSONEngine` zero-copy `RawSpan` tape parsing
    /// over line boundaries computed by NEON/AVX2 `ByteScanner.lineStarts`.
    static func parseNDJSON(
        bytes: [UInt8],
        lineStarts: [Int],
        budget: inout Budget
    ) throws(LeanError) -> LeanEnvironment {
        var state = ParseState()
        // Export files assign unique dense IDs; skipping the parse-time hash table cuts RAM & parse CPU sharply.
        state.env.sealForChecking()
        let lineCount = lineStarts.count
        let result: Result<LeanEnvironment, LeanError> = bytes.withUnsafeBytes { rawBuf in
            guard let base = rawBuf.baseAddress else { return .success(state.env) }
            for idx in 0 ..< lineCount {
                let lineNo = idx + 1
                do throws(LimitError) {
                    try budget.consumeSteps(operation: "LeanExportParser.parseNDJSON")
                } catch { return .failure(.limit(error)) }

                var lineStart = lineStarts[idx]
                var lineEnd = (idx + 1 < lineCount) ? (lineStarts[idx + 1] - 1) : bytes.count
                while lineStart < lineEnd && (bytes[lineStart] == 0x20 || bytes[lineStart] == 0x09) {
                    lineStart += 1
                }
                while lineEnd > lineStart
                    && (bytes[lineEnd - 1] == 0x0D || bytes[lineEnd - 1] == 0x20 || bytes[lineEnd - 1] == 0x09)
                {
                    lineEnd -= 1
                }
                guard lineStart < lineEnd else { continue }

                let lineRaw = unsafe UnsafeRawBufferPointer(start: base + lineStart, count: lineEnd - lineStart)
                let lineSpan = unsafe RawSpan(_unsafeBytes: lineRaw)
                do {
                    let lineResult: Result<Void, LeanError> = try AemiJSON.withParsed(lineSpan) { doc in
                        do throws(LeanError) {
                            try parseNDJSONObject(doc.root, line: lineNo, state: &state, budget: &budget)
                            return .success(())
                        } catch {
                            return .failure(error)
                        }
                    }
                    if case .failure(let err) = lineResult { return .failure(err) }
                } catch {
                    return .failure(.parseError(line: lineNo, message: "invalid NDJSON: \(error)"))
                }
            }
            return .success(state.env)
        }
        return try result.get()
    }

    private static func parseNDJSONObject(
        _ root: JSON,
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        guard root.isObject else { throw .parseError(line: line, message: "expected JSON object") }
        if root["meta"].exists { return }

        if let nameID = root["in"].int {
            try parseNDJSONName(root, id: nameID, line: line, state: &state)
            return
        }
        if let levelID = root["il"].int {
            try parseNDJSONLevel(root, id: levelID, line: line, state: &state, budget: &budget)
            return
        }
        if let exprID = root["ie"].int {
            try parseNDJSONExpr(root, id: exprID, line: line, state: &state, budget: &budget)
            return
        }
        try parseNDJSONDecl(root, line: line, state: &state)
    }

    private static func parseNDJSONName(
        _ root: JSON,
        id: Int,
        line: Int,
        state: inout ParseState
    ) throws(LeanError) {
        let strObj = root["str"]
        if strObj.isObject {
            guard let pre = strObj["pre"].int, let parent = state.name(pre), let part = strObj["str"].string else {
                throw .parseError(line: line, message: "malformed NDJSON Name.str")
            }
            state.setName(id, parent.isEmpty ? part : "\(parent).\(part)")
            return
        }
        let numObj = root["num"]
        if numObj.isObject {
            guard let pre = numObj["pre"].int, let parent = state.name(pre), let num = numObj["i"].int else {
                throw .parseError(line: line, message: "malformed NDJSON Name.num")
            }
            state.setName(id, parent.isEmpty ? "\(num)" : "\(parent).\(num)")
            return
        }
        throw .parseError(line: line, message: "unknown NDJSON name record")
    }

    private static func parseNDJSONLevel(
        _ root: JSON,
        id: Int,
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        if let innerIdx = root["succ"].int {
            guard let inner = state.level(innerIdx) else {
                throw .parseError(line: line, message: "unknown level index in succ")
            }
            state.setLevel(id, try state.env.internLevel(.succ(inner), budget: &budget))
            return
        }
        if let paramNameIdx = root["param"].int {
            guard let name = state.name(paramNameIdx) else {
                throw .parseError(line: line, message: "unknown name index in level param")
            }
            state.setLevel(id, try state.env.internLevel(.param(name), budget: &budget))
            return
        }
        let maxArr = root["max"]
        if maxArr.isArray {
            guard maxArr.count == 2,
                let a = maxArr[index: 0].int.flatMap({ state.level($0) }),
                let b = maxArr[index: 1].int.flatMap({ state.level($0) })
            else { throw .parseError(line: line, message: "malformed NDJSON Level.max") }
            state.setLevel(id, try state.env.internLevel(.max(a, b), budget: &budget))
            return
        }
        let imaxArr = root["imax"]
        if imaxArr.isArray {
            guard imaxArr.count == 2,
                let a = imaxArr[index: 0].int.flatMap({ state.level($0) }),
                let b = imaxArr[index: 1].int.flatMap({ state.level($0) })
            else { throw .parseError(line: line, message: "malformed NDJSON Level.imax") }
            state.setLevel(id, try state.env.internLevel(.imax(a, b), budget: &budget))
            return
        }
        throw .parseError(line: line, message: "unknown NDJSON level record")
    }
}
