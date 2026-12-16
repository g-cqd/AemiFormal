internal import FormalKernels
public import FormalSupport

/// High-throughput, zero-copy UTF-8 byte parser for Lean 4's `lean4export` text format
/// (ADR-0008 / Roadmap 0020), accelerated by NEON/AVX2 ``ByteScanner/lineStarts(in:mode:)``.
public enum LeanExportParser {
    struct ParseState {
        var env = LeanEnvironment()
        /// Dense lookup tables indexed by export ID (`-1` / `nil` = unset), avoiding dictionary hashing overhead.
        var names: [String?] = [""]
        var levelMap: [Int32] = [0]
        var exprMap: [Int32] = []
        /// Sliding proof-local map for streaming mode (`id >= proofWindowBaseID`), keeping `exprMap`
        /// O(shared types/defs) instead of O(100M total lines) on multi-gigabyte proofs.
        var streamingReclaimEnabled = false
        var lastNonProofExprCount = 0
        var proofWindowBaseID = 0
        var proofWindow: [Int32] = []

        mutating func setName(_ id: Int, _ value: String, line: Int) throws(LeanError) {
            guard id >= 0 else { throw .parseError(line: line, message: "negative name index \(id)") }
            if id < names.count && names[id] != nil {
                throw .parseError(line: line, message: "duplicate name index \(id)")
            }
            if id >= names.count { names.append(contentsOf: repeatElement(nil, count: id - names.count + 1)) }
            names[id] = value
        }

        func name(_ id: Int) -> String? { (id >= 0 && id < names.count) ? names[id] : nil }

        mutating func setLevel(_ id: Int, _ value: Int, line: Int) throws(LeanError) {
            guard id >= 0 else { throw .parseError(line: line, message: "negative level index \(id)") }
            if id < levelMap.count && levelMap[id] >= 0 {
                throw .parseError(line: line, message: "duplicate level index \(id)")
            }
            if id >= levelMap.count { levelMap.append(contentsOf: repeatElement(-1, count: id - levelMap.count + 1)) }
            levelMap[id] = Int32(value)
        }

        func level(_ id: Int) -> Int? {
            guard id >= 0, id < levelMap.count else { return nil }
            let v = levelMap[id]
            return v >= 0 ? Int(v) : nil
        }

        mutating func setExpr(_ id: Int, _ value: Int, line: Int) throws(LeanError) {
            guard id >= 0 else { throw .parseError(line: line, message: "negative expr index \(id)") }
            if expr(id) != nil {
                throw .parseError(line: line, message: "duplicate expr index \(id)")
            }
            if streamingReclaimEnabled && id >= proofWindowBaseID {
                let offset = id - proofWindowBaseID
                if offset >= proofWindow.count {
                    proofWindow.append(contentsOf: repeatElement(-1, count: offset - proofWindow.count + 1))
                }
                proofWindow[offset] = Int32(value)
                return
            }
            if id >= exprMap.count { exprMap.append(contentsOf: repeatElement(-1, count: id - exprMap.count + 1)) }
            exprMap[id] = Int32(value)
        }

        func expr(_ id: Int) -> Int? {
            if streamingReclaimEnabled && id >= proofWindowBaseID {
                let offset = id - proofWindowBaseID
                guard offset < proofWindow.count else { return nil }
                let v = proofWindow[offset]
                return v >= 0 ? Int(v) : nil
            }
            guard id >= 0, id < exprMap.count else { return nil }
            let v = exprMap[id]
            return v >= 0 ? Int(v) : nil
        }

        /// Flushes any proof-window entries into the permanent `exprMap` (called when a non-opaque decl commits).
        mutating func commitProofWindow(newWatermark: Int) {
            if !proofWindow.isEmpty {
                let needed = proofWindowBaseID + proofWindow.count
                if needed > exprMap.count {
                    exprMap.append(contentsOf: repeatElement(-1, count: needed - exprMap.count))
                }
                for i in 0 ..< proofWindow.count where proofWindow[i] >= 0 {
                    exprMap[proofWindowBaseID + i] = proofWindow[i]
                }
                proofWindowBaseID = needed
                proofWindow.removeAll(keepingCapacity: true)
            }
            lastNonProofExprCount = newWatermark
        }

        /// Discards the entire proof-local window in O(1) after verifying an opaque `#THM`.
        mutating func reclaimProofWindow() {
            if !proofWindow.isEmpty {
                proofWindowBaseID += proofWindow.count
                proofWindow.removeAll(keepingCapacity: true)
            }
        }
    }

    struct TokenSlice {
        let start: Int
        let end: Int
    }

    public static func parse(_ text: String, budget: inout Budget) throws(LeanError) -> LeanEnvironment {
        try parse(bytes: [UInt8](text.utf8), budget: &budget)
    }

    public static func parse(bytes: [UInt8], budget: inout Budget) throws(LeanError) -> LeanEnvironment {
        do { try budget.checkBytes(bytes.count, operation: "LeanExportParser.parse") } catch { throw .limit(error) }
        if bytes.count >= 5, bytes[0] == 0x6F, bytes[1] == 0x6C, bytes[2] == 0x65, bytes[3] == 0x61, bytes[4] == 0x6E {
            let reader = try LeanOLeanReader(bytes: bytes, budget: &budget)
            return try reader.loadEnvironment(budget: &budget)
        }
        let starts = ByteScanner.lineStarts(in: bytes)
        if isNDJSON(bytes) {
            return try parseNDJSON(bytes: bytes, lineStarts: starts, budget: &budget)
        }
        var state = ParseState()
        let lineCount = starts.count
        var tokens: [TokenSlice] = []
        tokens.reserveCapacity(12)

        for idx in 0 ..< lineCount {
            let lineNo = idx + 1
            do { try budget.consumeSteps(operation: "LeanExportParser.parse") } catch { throw .limit(error) }
            let lineStart = starts[idx]
            let rawEnd = (idx + 1 < lineCount) ? (starts[idx + 1] - 1) : bytes.count
            let lineEnd = (rawEnd > lineStart && bytes[rawEnd - 1] == 0x0D) ? (rawEnd - 1) : rawEnd
            try parseClassicLine(
                bytes,
                start: lineStart,
                end: lineEnd,
                lineNo: lineNo,
                tokens: &tokens,
                state: &state,
                budget: &budget
            )
        }
        return state.env
    }

    // swiftlint:disable:next function_parameter_count
    static func parseClassicLine(
        _ bytes: [UInt8],
        start: Int,
        end: Int,
        lineNo: Int,
        tokens: inout [TokenSlice],
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        tokens.removeAll(keepingCapacity: true)
        tokenizeLine(bytes, start: start, end: end, into: &tokens)
        guard !tokens.isEmpty else { return }
        let firstByte = bytes[tokens[0].start]
        if firstByte == 0x3B
            || (firstByte == 0x2D && tokens[0].end - tokens[0].start >= 2 && bytes[tokens[0].start + 1] == 0x2D)
        {
            return
        }
        if lineNo == 1, tokens.count == 1, containsByte(bytes, slice: tokens[0], byte: 0x2E) { return }

        if firstByte == 0x23 {
            try parseDeclarationRecord(bytes, tokens: tokens, line: lineNo, state: &state)
        } else if tokens.count >= 2, let id = parseInt(bytes, tokens[0]), id >= 0 {
            try parseIndexedRecord(bytes, id: id, tokens: tokens, line: lineNo, state: &state, budget: &budget)
        } else {
            throw .parseError(line: lineNo, message: "unrecognized record")
        }
    }

    private static func tokenizeLine(_ bytes: [UInt8], start: Int, end: Int, into out: inout [TokenSlice]) {
        var i = start
        while i < end {
            while i < end && (bytes[i] == 0x20 || bytes[i] == 0x09) { i += 1 }
            guard i < end else { break }
            let tokStart = i
            while i < end && bytes[i] != 0x20 && bytes[i] != 0x09 { i += 1 }
            out.append(TokenSlice(start: tokStart, end: i))
        }
    }

    /// Converts an ASCII decimal digit byte (`0x30...0x39`) to its numeric value `0...9`.
    ///
    /// @fc:proof realizes smt2:asciiDigitValue
    /// @fc:spec requires: byte >= 48
    /// @fc:spec requires: byte <= 57
    /// @fc:spec ensures: result <= 9
    static func asciiDigitValue(_ byte: UInt8) -> UInt8 {
        byte - 48
    }

    static func parseInt(_ bytes: [UInt8], _ slice: TokenSlice) -> Int? {
        guard slice.start < slice.end else { return nil }
        var value = 0
        for i in slice.start ..< slice.end {
            let b = bytes[i]
            guard b >= 0x30 && b <= 0x39 else { return nil }
            let (mul, ov1) = value.multipliedReportingOverflow(by: 10)
            let (add, ov2) = mul.addingReportingOverflow(Int(asciiDigitValue(b)))
            if ov1 || ov2 { return nil }
            value = add
        }
        return value
    }

    static func parseBinder(_ bytes: [UInt8], _ slice: TokenSlice) -> LeanExpr.BinderInfo? {
        guard slice.end - slice.start == 3, bytes[slice.start] == 0x23, bytes[slice.start + 1] == 0x42 else {
            return nil
        }
        return switch bytes[slice.start + 2] {
            case 0x44: .default
            case 0x49: .implicit
            case 0x53: .strictImplicit
            case 0x43: .instImplicit
            default: nil
        }
    }

    private static func containsByte(_ bytes: [UInt8], slice: TokenSlice, byte: UInt8) -> Bool {
        for i in slice.start ..< slice.end where bytes[i] == byte { return true }
        return false
    }
}
