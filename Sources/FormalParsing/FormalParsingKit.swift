public import FormalSupport

/// Error-recovering iterative expression parser built on ``PrecedenceTable`` and ``SyntaxTape``
/// with synchronization-set recovery (Roadmap 0039 + 0005). Guaranteed never to trap on any bytes.
public enum FormalParsingKit {
    public struct Token: Equatable, Sendable {
        public enum Kind: Equatable, Sendable {
            case ident
            case number
            case op
            case lParen
            case rParen
            case comma
            case eof
        }

        public let kind: Kind
        public let text: String
        public let range: ByteRange
    }

    private static func makeRange(_ start: Int, _ end: Int) -> ByteRange {
        ByteRange(start: start, end: max(start, end)) ?? .zero
    }

    /// Tokenizes arbitrary UTF-8 bytes without ever trapping.
    // swiftlint:disable:next cyclomatic_complexity
    public static func tokenize(_ bytes: [UInt8], budget: inout Budget) throws(LimitError) -> [Token] {
        var out: [Token] = []
        var i = 0
        while i < bytes.count {
            try budget.consumeSteps(operation: "FormalParsingKit.tokenize")
            let b = bytes[i]
            if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D {
                i += 1
                continue
            }
            if b == 0x28 {
                out.append(Token(kind: .lParen, text: "(", range: makeRange(i, i + 1)))
                i += 1
            } else if b == 0x29 {
                out.append(Token(kind: .rParen, text: ")", range: makeRange(i, i + 1)))
                i += 1
            } else if b == 0x2C {
                out.append(Token(kind: .comma, text: ",", range: makeRange(i, i + 1)))
                i += 1
            } else if b >= 0x30 && b <= 0x39 {
                let start = i
                while i < bytes.count && bytes[i] >= 0x30 && bytes[i] <= 0x39 { i += 1 }
                let text = String(decoding: bytes[start ..< i], as: UTF8.self)
                out.append(Token(kind: .number, text: text, range: makeRange(start, i)))
            } else if isIdentStart(b) {
                let start = i
                while i < bytes.count && isIdentCont(bytes[i]) { i += 1 }
                let text = String(decoding: bytes[start ..< i], as: UTF8.self)
                out.append(Token(kind: .ident, text: text, range: makeRange(start, i)))
            } else {
                let start = i
                i += 1
                if b == 0x5C, i < bytes.count, bytes[i] == 0x2F || isIdentStart(bytes[i]) {
                    if bytes[i] == 0x2F { i += 1 } else { while i < bytes.count && isIdentStart(bytes[i]) { i += 1 } }
                } else if (b == 0x2F && i < bytes.count && bytes[i] == 0x5C)
                    || (b == 0x3D && i < bytes.count && bytes[i] == 0x3E)
                    || (b == 0x3C && i < bytes.count && bytes[i] == 0x3D)
                {
                    i += 1
                    if b == 0x3C && i < bytes.count && bytes[i] == 0x3E { i += 1 }
                }
                let text = String(decoding: bytes[start ..< i], as: UTF8.self)
                out.append(Token(kind: .op, text: text, range: makeRange(start, i)))
            }
        }
        out.append(Token(kind: .eof, text: "", range: makeRange(bytes.count, bytes.count)))
        return out
    }

    /// Parses `bytes` into a ``SyntaxTape`` using `table` with error recovery on malformed inputs.
    // swiftlint:disable:next cyclomatic_complexity
    public static func parseExpression(
        _ bytes: [UInt8],
        table: PrecedenceTable = .tlaStandard(),
        budget: inout Budget
    ) throws(LimitError) -> SyntaxTape {
        let tokens = try tokenize(bytes, budget: &budget)
        var tape = SyntaxTape()
        var opStack: [Token] = []
        var valStack: [Int32] = []
        var expectingVal = true

        for tok in tokens {
            try budget.consumeSteps(operation: "FormalParsingKit.parse")
            if tok.kind == .eof { break }
            if expectingVal {
                handleValueToken(tok, opStack: &opStack, valStack: &valStack, tape: &tape, expectingVal: &expectingVal)
            } else {
                handleOperatorToken(
                    tok,
                    table: table,
                    opStack: &opStack,
                    valStack: &valStack,
                    tape: &tape,
                    expectingVal: &expectingVal
                )
            }
        }
        while let top = opStack.popLast() {
            if top.kind == .op {
                reduceBinary(op: top, valStack: &valStack, tape: &tape)
            } else if top.kind == .lParen {
                tape.recordDiagnostic(Diagnostic(.error, at: top.range, "unclosed `(`"))
            }
        }
        if expectingVal && tokens.count > 1 {
            let lastRange = tokens[tokens.count - 2].range
            tape.recordDiagnostic(Diagnostic(.error, at: lastRange, "trailing operator"))
        }
        return tape
    }

    private static func handleValueToken(
        _ tok: Token,
        opStack: inout [Token],
        valStack: inout [Int32],
        tape: inout SyntaxTape,
        expectingVal: inout Bool
    ) {
        switch tok.kind {
            case .number:
                valStack.append(tape.append(TapeSlot(kind: .number, range: tok.range, text: tok.text)))
                expectingVal = false
            case .ident:
                valStack.append(tape.append(TapeSlot(kind: .ident, range: tok.range, text: tok.text)))
                expectingVal = false
            case .lParen:
                opStack.append(tok)
            default:
                tape.recordDiagnostic(Diagnostic(.error, at: tok.range, "unexpected `\(tok.text)`"))
                valStack.append(tape.append(TapeSlot(kind: .error, range: tok.range, text: tok.text)))
                expectingVal = false
        }
    }

    // swiftlint:disable:next function_parameter_count
    private static func handleOperatorToken(
        _ tok: Token,
        table: PrecedenceTable,
        opStack: inout [Token],
        valStack: inout [Int32],
        tape: inout SyntaxTape,
        expectingVal: inout Bool
    ) {
        switch tok.kind {
            case .op:
                while let top = opStack.last, top.kind == .op {
                    let rel = table.compare(stacked: top.text, incoming: tok.text)
                    if rel == .ambiguous {
                        tape.recordDiagnostic(
                            Diagnostic(
                                .error,
                                at: tok.range,
                                "ambiguous precedence between `\(top.text)` and `\(tok.text)`"
                            )
                        )
                        break
                    }
                    guard rel == .reduce else {
                        break
                    }
                    reduceBinary(op: opStack.removeLast(), valStack: &valStack, tape: &tape)
                }
                opStack.append(tok)
                expectingVal = true
            case .rParen:
                while let top = opStack.last, top.kind == .op {
                    reduceBinary(op: opStack.removeLast(), valStack: &valStack, tape: &tape)
                }
                if opStack.last?.kind == .lParen {
                    _ = opStack.removeLast()
                } else {
                    tape.recordDiagnostic(Diagnostic(.error, at: tok.range, "unmatched `)`"))
                }
            default:
                tape.recordDiagnostic(Diagnostic(.error, at: tok.range, "expected operator, found `\(tok.text)`"))
        }
    }

    private static func reduceBinary(op: Token, valStack: inout [Int32], tape: inout SyntaxTape) {
        let rhs = valStack.popLast() ?? -1
        let lhs = valStack.popLast() ?? -1
        let first = min(lhs, rhs)
        valStack.append(
            tape.append(TapeSlot(kind: .binary, range: op.range, text: op.text, firstChild: first, childCount: 2))
        )
    }

    private static func isIdentStart(_ b: UInt8) -> Bool {
        (b >= 0x41 && b <= 0x5A) || (b >= 0x61 && b <= 0x7A) || b == 0x5F
    }

    private static func isIdentCont(_ b: UInt8) -> Bool {
        isIdentStart(b) || (b >= 0x30 && b <= 0x39)
    }
}
