public import FormalSupport

/// Extracts and tokenizes a PlusCal `--algorithm` / `--fair algorithm` block.
public enum PlusCalLexer {
    public struct ExtractedBlock: Equatable, Sendable {
        public let body: String
        public let outerModuleName: String?
        public let outerPrefix: String
        public let outerSuffix: String
    }

    public static func extractAlgorithmBlock(_ source: String) throws(PlusCalError) -> ExtractedBlock {
        let bytes = Array(source.utf8)
        let algStart =
            findBytes(Array("--fair algorithm".utf8), in: bytes, from: 0)
            ?? findBytes(Array("--algorithm".utf8), in: bytes, from: 0)
        guard let algStart else { throw .missingAlgorithm }

        var outerModuleName: String?
        if let modIdx = findBytes(Array("MODULE ".utf8), in: bytes, from: 0) {
            var end = modIdx + 7
            while end < bytes.count, isIdentCont(bytes[end]) { end += 1 }
            if end > modIdx + 7 {
                outerModuleName = String(decoding: bytes[(modIdx + 7) ..< end], as: UTF8.self)
            }
        }

        if let openComment = findLastBytes(Array("(*".utf8), in: bytes, before: algStart),
            let closeComment = findBytes(Array("*)".utf8), in: bytes, from: algStart)
        {
            let body = String(decoding: bytes[algStart ..< closeComment], as: UTF8.self)
            let prefix = String(decoding: bytes[..<openComment], as: UTF8.self)
            let suffix = String(decoding: bytes[(closeComment + 2)...], as: UTF8.self)
            return ExtractedBlock(
                body: body,
                outerModuleName: outerModuleName,
                outerPrefix: prefix,
                outerSuffix: suffix
            )
        }
        return ExtractedBlock(
            body: String(decoding: bytes[algStart...], as: UTF8.self),
            outerModuleName: outerModuleName,
            outerPrefix: "",
            outerSuffix: ""
        )
    }

    private static func findBytes(_ needle: [UInt8], in haystack: [UInt8], from start: Int) -> Int? {
        guard !needle.isEmpty, start + needle.count <= haystack.count else { return nil }
        for idx in start ... (haystack.count - needle.count) {
            var ok = true
            for k in 0 ..< needle.count where haystack[idx + k] != needle[k] {
                ok = false
                break
            }
            if ok { return idx }
        }
        return nil
    }

    private static func findLastBytes(_ needle: [UInt8], in haystack: [UInt8], before end: Int) -> Int? {
        guard !needle.isEmpty, end >= needle.count else { return nil }
        for idx in stride(from: end - needle.count, through: 0, by: -1) {
            var ok = true
            for k in 0 ..< needle.count where haystack[idx + k] != needle[k] {
                ok = false
                break
            }
            if ok { return idx }
        }
        return nil
    }

    public static func tokenize(_ source: String, budget: inout Budget) throws(PlusCalError) -> [PlusCalToken] {
        let bytes = Array(source.utf8)
        var i = 0
        var tokens: [PlusCalToken] = []

        while i < bytes.count {
            do { try budget.consumeSteps(operation: "pluscal.lex") } catch { throw .limitExceeded(error) }
            let b = bytes[i]
            if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D {
                i += 1
                continue
            }
            if b == 0x5C, i + 1 < bytes.count, bytes[i + 1] == 0x2A {  // \* line comment
                while i < bytes.count, bytes[i] != 0x0A { i += 1 }
                continue
            }
            if b == 0x28, i + 1 < bytes.count, bytes[i + 1] == 0x2A {  // (* block comment *)
                i += 2
                while i + 1 < bytes.count, !(bytes[i] == 0x2A && bytes[i + 1] == 0x29) { i += 1 }
                i = min(bytes.count, i + 2)
                continue
            }
            if b == 0x22 {
                tokens.append(try lexString(bytes, index: &i))
                continue
            }
            if isDigit(b) {
                let start = i
                while i < bytes.count, isDigit(bytes[i]) { i += 1 }
                let text = String(decoding: bytes[start ..< i], as: UTF8.self)
                tokens.append(PlusCalToken(kind: .number(text), text: text, offset: start))
                continue
            }
            if isIdentStart(b) {
                let start = i
                while i < bytes.count, isIdentCont(bytes[i]) { i += 1 }
                let text = String(decoding: bytes[start ..< i], as: UTF8.self)
                tokens.append(PlusCalToken(kind: .ident(text), text: text, offset: start))
                continue
            }
            if b == 0x5C, i + 1 < bytes.count, isIdentStart(bytes[i + 1]) {
                let start = i
                i += 1
                while i < bytes.count, isIdentCont(bytes[i]) { i += 1 }
                let text = String(decoding: bytes[start ..< i], as: UTF8.self)
                tokens.append(PlusCalToken(kind: .symbol(text), text: text, offset: start))
                continue
            }
            tokens.append(lexOperator(bytes, index: &i))
        }
        tokens.append(PlusCalToken(kind: .eof, text: "", offset: bytes.count))
        return tokens
    }

    private static func lexString(_ bytes: [UInt8], index: inout Int) throws(PlusCalError) -> PlusCalToken {
        let start = index
        index += 1
        while index < bytes.count {
            if bytes[index] == 0x5C, index + 1 < bytes.count {
                index += 2
                continue
            }
            if bytes[index] == 0x22 {
                index += 1
                let text = String(decoding: bytes[start ..< index], as: UTF8.self)
                return PlusCalToken(kind: .string(text), text: text, offset: start)
            }
            index += 1
        }
        throw .syntaxError("unterminated string literal in PlusCal")
    }

    private static func lexOperator(_ bytes: [UInt8], index: inout Int) -> PlusCalToken {
        let start = index
        let multi = ["--", ":=", "||", "==", "..", "/\\", "\\/", "=>", "<=", ">=", "/=", "<=>", "<<", ">>", "|->"]
        for op in multi {
            let opBytes = Array(op.utf8)
            if start + opBytes.count <= bytes.count {
                var matched = true
                for k in 0 ..< opBytes.count where bytes[start + k] != opBytes[k] {
                    matched = false
                    break
                }
                if matched {
                    index += opBytes.count
                    return PlusCalToken(kind: .symbol(op), text: op, offset: start)
                }
            }
        }
        index += 1
        let text = String(decoding: [bytes[start]], as: UTF8.self)
        return PlusCalToken(kind: .symbol(text), text: text, offset: start)
    }

    /// @fc:proof realizes smt2:remainingBytes
    /// @fc:spec requires: offset >= 0
    /// @fc:spec requires: count >= offset
    /// @fc:spec ensures: result >= 0
    /// @fc:spec ensures: result <= count
    /// @fc:spec ensures: offset + result == count
    public static func remainingBytes(offset: Int, count: Int) -> Int {
        count - offset
    }

    private static func isDigit(_ b: UInt8) -> Bool { b >= 0x30 && b <= 0x39 }
    private static func isIdentStart(_ b: UInt8) -> Bool {
        (b >= 0x41 && b <= 0x5A) || (b >= 0x61 && b <= 0x7A) || b == 0x5F
    }
    private static func isIdentCont(_ b: UInt8) -> Bool { isIdentStart(b) || isDigit(b) }
}
