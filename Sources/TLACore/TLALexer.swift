internal import FormalKernels
public import FormalSupport

/// Iterative UTF-8 byte lexer for TLA+ modules (Roadmap 0004), accelerated with SIMD byte scanners.
public enum TLALexer {
    private static let keywords: Set<String> = [
        "MODULE", "EXTENDS", "VARIABLES", "VARIABLE", "CONSTANTS", "CONSTANT",
        "IF", "THEN", "ELSE", "LET", "IN", "CASE", "OTHER", "UNCHANGED", "TRUE", "FALSE",
        "Cardinality", "EXCEPT", "DOMAIN", "UNION", "SUBSET", "CHOOSE"
    ]

    public static func lex(_ source: String, budget: inout Budget) throws(TLAError) -> [TLAToken] {
        let bytes = [UInt8](source.utf8)
        do { try budget.checkBytes(bytes.count, operation: "TLALexer.lex") } catch { throw .limit(error) }
        var tokens: [TLAToken] = []
        var i = 0
        while i < bytes.count {
            do { try budget.consumeSteps(operation: "TLALexer.lex") } catch { throw .limit(error) }
            if let token = try nextToken(bytes, index: &i, budget: &budget) {
                tokens.append(token)
            }
        }
        tokens.append(TLAToken(kind: .eof, range: makeRange(bytes.count, bytes.count)))
        return tokens
    }

    private static func nextToken(
        _ bytes: [UInt8],
        index i: inout Int,
        budget: inout Budget
    ) throws(TLAError) -> TLAToken? {
        let n = bytes.count
        let b = bytes[i]
        if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D {
            i = ByteScanner.skipWhitespace(in: bytes, from: i)
            return nil
        }
        if b == 0x5C, i + 1 < n, bytes[i + 1] == 0x2A {
            i += 2
            while i < n && bytes[i] != 0x0A { i += 1 }
            return nil
        }
        if b == 0x28, i + 1 < n, bytes[i + 1] == 0x2A {
            try skipBlockComment(bytes, index: &i, budget: &budget)
            return nil
        }
        if b == 0x2D || b == 0x3D {
            let run = countRun(bytes, from: i, byte: b)
            if run >= 4 {
                let kind: TLAToken.Kind = b == 0x2D ? .moduleHeader : .moduleEnd
                let tok = TLAToken(kind: kind, range: makeRange(i, i + run))
                i += run
                return tok
            }
        }
        if b == 0x22 { return try lexString(bytes, index: &i) }
        if isDigit(b) { return try lexInteger(bytes, index: &i) }
        if isIdentStart(b) {
            let start = i
            i = ByteScanner.scanIdentifier(in: bytes, from: i)
            let word = String(decoding: bytes[start ..< i], as: UTF8.self)
            return TLAToken(
                kind: keywords.contains(word) ? .keyword(word) : .identifier(word),
                range: makeRange(start, i)
            )
        }
        if let (kind, len) = matchOperator(bytes, at: i) {
            let tok = TLAToken(kind: kind, range: makeRange(i, i + len))
            i += len
            return tok
        }
        throw .lexError(range: makeRange(i, i + 1), message: "unexpected byte 0x\(String(b, radix: 16))")
    }

    private static func skipBlockComment(_ bytes: [UInt8], index i: inout Int, budget: inout Budget) throws(TLAError) {
        let start = i
        var depth = 1
        i += 2
        while i < bytes.count && depth > 0 {
            do { try budget.consumeSteps(operation: "TLALexer.comment") } catch { throw .limit(error) }
            if bytes[i] == 0x28, i + 1 < bytes.count, bytes[i + 1] == 0x2A {
                depth += 1
                i += 2
            } else if bytes[i] == 0x2A, i + 1 < bytes.count, bytes[i + 1] == 0x29 {
                depth -= 1
                i += 2
            } else {
                i += 1
            }
        }
        guard depth == 0 else {
            throw .lexError(range: makeRange(start, bytes.count), message: "unterminated (* ... *) comment")
        }
    }

    private static func lexString(_ bytes: [UInt8], index i: inout Int) throws(TLAError) -> TLAToken {
        let start = i
        i += 1
        var value: [UInt8] = []
        while i < bytes.count && bytes[i] != 0x22 {
            if bytes[i] == 0x5C, i + 1 < bytes.count { i += 1 }
            value.append(bytes[i])
            i += 1
        }
        guard i < bytes.count else {
            throw .lexError(range: makeRange(start, bytes.count), message: "unterminated string literal")
        }
        i += 1
        return TLAToken(kind: .string(String(decoding: value, as: UTF8.self)), range: makeRange(start, i))
    }

    private static func lexInteger(_ bytes: [UInt8], index i: inout Int) throws(TLAError) -> TLAToken {
        let start = i
        while i < bytes.count && isDigit(bytes[i]) { i += 1 }
        let text = String(decoding: bytes[start ..< i], as: UTF8.self)
        guard let number = Int(text) else {
            throw .lexError(range: makeRange(start, i), message: "integer literal `\(text)` out of range")
        }
        return TLAToken(kind: .integer(number), range: makeRange(start, i))
    }

    private static func matchOperator(_ bytes: [UInt8], at i: Int) -> (TLAToken.Kind, Int)? {
        let n = bytes.count
        let b = bytes[i]
        if b == 0x5C { return matchBackslashOperator(bytes, at: i) }
        if i + 2 < n {
            let tri = (bytes[i], bytes[i + 1], bytes[i + 2])
            if tri == (0x3C, 0x3D, 0x3E) { return (.iff, 3) }
            if tri == (0x7C, 0x2D, 0x3E) { return (.mapsTo, 3) }
        }
        if i + 1 < n, let pair = matchTwoByteOperator(bytes[i], bytes[i + 1]) { return (pair, 2) }
        return matchSingleByteOperator(b).map { ($0, 1) }
    }

    private static func matchBackslashOperator(_ bytes: [UInt8], at i: Int) -> (TLAToken.Kind, Int)? {
        if i + 1 < bytes.count, bytes[i + 1] == 0x2F { return (.or, 2) }
        var end = i + 1
        while end < bytes.count && isIdentContinue(bytes[end]) { end += 1 }
        let word = String(decoding: bytes[(i + 1) ..< end], as: UTF8.self)
        switch word {
            case "in": return (.mem, end - i)
            case "notin": return (.notMem, end - i)
            case "subseteq": return (.subseteq, end - i)
            case "union", "cup": return (.union, end - i)
            case "intersect", "cap": return (.intersect, end - i)
            case "E": return (.exists, end - i)
            case "A": return (.forall, end - i)
            case "div": return (.div, end - i)
            case "o": return (.concat, end - i)
            case "": return (.setMinus, 1)
            default: return nil
        }
    }

    private static func matchTwoByteOperator(_ a: UInt8, _ b: UInt8) -> TLAToken.Kind? {
        switch (a, b) {
            case (0x3D, 0x3D): .define
            case (0x2F, 0x5C): .and
            case (0x3D, 0x3E): .implies
            case (0x2D, 0x3E): .arrow
            case (0x2F, 0x3D): .neq
            case (0x3C, 0x3D): .le
            case (0x3E, 0x3D): .ge
            case (0x2E, 0x2E): .dotDot
            case (0x3C, 0x3C): .lAngle
            case (0x3E, 0x3E): .rAngle
            case (0x5B, 0x5D): .box
            default: nil
        }
    }

    private static func matchSingleByteOperator(_ b: UInt8) -> TLAToken.Kind? {
        switch b {
            case 0x3D: .eq
            case 0x23: .neq
            case 0x3C: .lt
            case 0x3E: .gt
            case 0x7E: .not
            case 0x2B: .plus
            case 0x2D: .minus
            case 0x2A: .star
            case 0x25: .mod
            case 0x27: .prime
            case 0x28: .lParen
            case 0x29: .rParen
            case 0x7B: .lBrace
            case 0x7D: .rBrace
            case 0x5B: .lBracket
            case 0x5D: .rBracket
            case 0x2C: .comma
            case 0x3A: .colon
            case 0x2E: .dot
            case 0x21: .bang
            default: nil
        }
    }

    private static func countRun(_ bytes: [UInt8], from start: Int, byte: UInt8) -> Int {
        var i = start
        while i < bytes.count && bytes[i] == byte { i += 1 }
        return i - start
    }

    private static func makeRange(_ start: Int, _ end: Int) -> ByteRange { ByteRange(start: start, end: end) ?? .zero }
    private static func isDigit(_ b: UInt8) -> Bool { b >= 0x30 && b <= 0x39 }
    private static func isIdentStart(_ b: UInt8) -> Bool {
        (b >= 0x41 && b <= 0x5A) || (b >= 0x61 && b <= 0x7A) || b == 0x5F
    }
    private static func isIdentContinue(_ b: UInt8) -> Bool { isIdentStart(b) || isDigit(b) }
}
