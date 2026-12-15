public import FormalSupport

/// Strictly iterative S-expression lexer & SMT-LIB2 `QF_BV` parser (ADR-0003).
public enum SMTLibParser {
    /// Upper bound on bit-vector width to prevent unbounded memory amplification (RT-6).
    public static let maxBitVecWidth = 65_536

    enum Token: Equatable {
        case lParen
        case rParen
        case atom(String)
        case quotedSymbol(String)
        case stringLit(String)
    }

    enum SExpr {
        case atom(String)
        case quotedSymbol(String)
        case stringLit(String)
        case list([SExpr])

        var symbolName: String? {
            switch self {
                case .quotedSymbol(let s):
                    return s
                case .atom(let s):
                    guard !s.isEmpty, s != "true", s != "false", !s.hasPrefix("#"), !s.hasPrefix(":"),
                        let first = s.utf8.first, first < 0x30 || first > 0x39
                    else { return nil }
                    return s
                case .stringLit, .list:
                    return nil
            }
        }
    }

    public static func parse(_ source: String, budget: inout Budget) throws(SATError) -> SMTScript {
        let tokens = try lex(source, budget: &budget)
        let topLists = try parseSExprs(tokens, budget: &budget)
        var builder = ScriptBuilder(budget: budget)
        for expr in topLists {
            try builder.parseCommand(expr)
            if builder.didExit { break }
        }
        budget = builder.budget
        return builder.script
    }

    // swiftlint:disable:next cyclomatic_complexity
    private static func lex(_ source: String, budget: inout Budget) throws(SATError) -> [Token] {
        let bytes = Array(source.utf8)
        var tokens: [Token] = []
        var i = 0
        let n = bytes.count
        while i < n {
            let b = bytes[i]
            if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D {
                i += 1
                continue
            }
            if b == 0x3B {
                while i < n && bytes[i] != 0x0A { i += 1 }
                continue
            }
            if b == 0x28 || b == 0x29 {
                tokens.append(b == 0x28 ? .lParen : .rParen)
                i += 1
                continue
            }
            do { try budget.consumeSteps(operation: "SMTLibParser.lex") } catch { throw .limit(error) }
            if b == 0x22 {
                tokens.append(.stringLit(try lexStringLiteral(bytes, index: &i, budget: &budget)))
                continue
            }
            if b == 0x7C {
                i += 1
                let start = i
                while i < n && bytes[i] != 0x7C {
                    if (i - start) & 0xFF == 0 {
                        do { try budget.consumeSteps(operation: "SMTLibParser.lexQuoted") } catch {
                            throw .limit(error)
                        }
                    }
                    i += 1
                }
                guard i < n else { throw .parseError("unterminated quoted symbol") }
                tokens.append(.quotedSymbol(String(decoding: bytes[start ..< i], as: UTF8.self)))
                i += 1
                continue
            }
            let start = i
            while i < n {
                let c = bytes[i]
                if c == 0x20 || c == 0x09 || c == 0x0A || c == 0x0D || c == 0x28 || c == 0x29 || c == 0x3B
                    || c == 0x22 || c == 0x7C
                {
                    break
                }
                i += 1
            }
            tokens.append(.atom(String(decoding: bytes[start ..< i], as: UTF8.self)))
        }
        return tokens
    }

    private static func lexStringLiteral(
        _ bytes: [UInt8],
        index i: inout Int,
        budget: inout Budget
    ) throws(SATError) -> String {
        let n = bytes.count
        i += 1
        var out: [UInt8] = []
        while i < n {
            if out.count & 0xFF == 0 {
                do { try budget.consumeSteps(operation: "SMTLibParser.lexString") } catch { throw .limit(error) }
            }
            let c = bytes[i]
            if c == 0x22 {
                if i + 1 < n && bytes[i + 1] == 0x22 {
                    out.append(0x22)
                    i += 2
                    continue
                }
                i += 1
                return String(decoding: out, as: UTF8.self)
            }
            out.append(c)
            i += 1
        }
        throw .parseError("unterminated string literal")
    }

    private static func parseSExprs(_ tokens: [Token], budget: inout Budget) throws(SATError) -> [SExpr] {
        var stack: [[SExpr]] = [[]]
        for tok in tokens {
            do { try budget.consumeSteps(operation: "SMTLibParser.parseSExprs") } catch { throw .limit(error) }
            switch tok {
                case .lParen:
                    // Strictly iterative (heap array stack, zero host recursion): bounded by step/node
                    // budget so arbitrary parenthesis depth works in O(N) linear time (Report #13)!
                    stack.append([])
                case .rParen:
                    guard stack.count > 1, let finished = stack.popLast() else {
                        throw .parseError("unmatched `)` in SMT-LIB2 input")
                    }
                    stack[stack.count - 1].append(.list(finished))
                case .atom(let s):
                    stack[stack.count - 1].append(.atom(s))
                case .quotedSymbol(let s):
                    stack[stack.count - 1].append(.quotedSymbol(s))
                case .stringLit(let s):
                    stack[stack.count - 1].append(.stringLit(s))
            }
        }
        guard stack.count == 1 else { throw .parseError("unclosed `(` in SMT-LIB2 input") }
        return stack[0]
    }

    static func checkBitWidth(_ width: Int, operation: String, budget: inout Budget) throws(SATError) {
        guard width > 0, width <= maxBitVecWidth else {
            throw .typeError("bit-vector width \(width) out of bounds")
        }
        do { try budget.checkNodes(width, operation: operation) } catch { throw .limit(error) }
    }

    static func decodeHexBits(_ hex: String, budget: inout Budget) throws(SATError) -> [Bool] {
        guard !hex.isEmpty else { throw .parseError("empty hex literal") }
        guard hex.utf8.count <= maxBitVecWidth / 4 else {
            throw .typeError("bit-vector width exceeds limit")
        }
        let width = hex.utf8.count * 4
        try checkBitWidth(width, operation: "SMTLibParser.decodeHexBits", budget: &budget)
        var msbBits: [Bool] = []
        msbBits.reserveCapacity(width)
        for b in hex.utf8 {
            let nibble: UInt8
            if b >= 0x30 && b <= 0x39 {
                nibble = b - 0x30
            } else if b >= 0x61 && b <= 0x66 {
                nibble = b - 0x61 + 10
            } else if b >= 0x41 && b <= 0x46 {
                nibble = b - 0x41 + 10
            } else {
                throw .parseError("invalid hex digit in `#x\(hex)`")
            }
            msbBits.append((nibble & 8) != 0)
            msbBits.append((nibble & 4) != 0)
            msbBits.append((nibble & 2) != 0)
            msbBits.append((nibble & 1) != 0)
        }
        return Array(msbBits.reversed())
    }

    static func decodeBinBits(_ bin: String, budget: inout Budget) throws(SATError) -> [Bool] {
        guard !bin.isEmpty else { throw .parseError("empty binary literal") }
        let width = bin.utf8.count
        try checkBitWidth(width, operation: "SMTLibParser.decodeBinBits", budget: &budget)
        var msbBits: [Bool] = []
        msbBits.reserveCapacity(width)
        for b in bin.utf8 {
            guard b == 0x30 || b == 0x31 else { throw .parseError("invalid binary digit in `#b\(bin)`") }
            msbBits.append(b == 0x31)
        }
        return Array(msbBits.reversed())
    }

    static func decodeDecimalBits(_ dec: String, width: Int, budget: inout Budget) throws(SATError) -> [Bool] {
        guard !dec.isEmpty else { throw .parseError("empty decimal bv literal") }
        try checkBitWidth(width, operation: "SMTLibParser.decodeDecimalBits", budget: &budget)
        var digits: [UInt8] = []
        digits.reserveCapacity(dec.utf8.count)
        for b in dec.utf8 {
            guard b >= 0x30 && b <= 0x39 else { throw .parseError("invalid decimal bv literal `\(dec)`") }
            digits.append(b - 0x30)
        }
        if width <= 64, let val = UInt64(dec) {
            return (0 ..< width).map { ((val >> UInt64($0)) & 1) != 0 }
        }
        var bits: [Bool] = []
        bits.reserveCapacity(width)
        for _ in 0 ..< width {
            if digits.isEmpty {
                bits.append(contentsOf: repeatElement(false, count: width - bits.count))
                break
            }
            do {
                try budget.consumeSteps(max(1, digits.count), operation: "SMTLibParser.decodeDecimalBits")
            } catch {
                throw .limit(error)
            }
            var carry = 0
            var next: [UInt8] = []
            for d in digits {
                let cur = carry * 10 + Int(d)
                let q = cur / 2
                carry = cur & 1
                if !next.isEmpty || q > 0 { next.append(UInt8(q)) }
            }
            bits.append(carry == 1)
            digits = next
        }
        return bits
    }
}
