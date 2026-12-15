public import FormalSupport

/// Strictly iterative, arena-backed S-expression lexer & SMT-LIB2 `QF_BV` parser (ADR-0003).
/// Stores S-expressions in a flat `[SExprNode]` arena (indices, zero nested enum/array ARC trees),
/// so parsing AND deallocating arbitrarily deep parenthesized expressions (100,000+ levels) runs
/// in O(N) linear time with O(1) host stack and zero recursive `_swift_release_dealloc` (Report #15 §1)!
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

    enum SExprNode {
        case atom(String)
        case quotedSymbol(String)
        case stringLit(String)
        case list(start: Int, count: Int)
    }

    struct SExprArena {
        var nodes: [SExprNode] = []
        var children: [Int] = []

        func symbolName(_ id: Int) -> String? {
            switch nodes[id] {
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

        func listSlice(_ id: Int) -> ArraySlice<Int>? {
            guard case .list(let start, let count) = nodes[id] else { return nil }
            return children[start ..< (start + count)]
        }

        mutating func add(_ node: SExprNode) -> Int {
            let id = nodes.count
            nodes.append(node)
            return id
        }

        mutating func addList(_ items: [Int]) -> Int {
            let start = children.count
            children.append(contentsOf: items)
            return add(.list(start: start, count: items.count))
        }
    }

    public static func parse(_ source: String, budget: inout Budget) throws(SATError) -> SMTScript {
        let tokens = try lex(source, budget: &budget)
        let (arena, topLists) = try parseSExprs(tokens, budget: &budget)
        var builder = ScriptBuilder(arena: arena, budget: budget)
        for exprID in topLists {
            try builder.parseCommand(exprID)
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
                do { try budget.consumeSteps(operation: "SMTLibParser.lex") } catch { throw .limit(error) }
                tokens.append(b == 0x28 ? .lParen : .rParen)
                i += 1
                continue
            }
            if b == 0x7C {
                do { try budget.consumeSteps(operation: "SMTLibParser.lex") } catch { throw .limit(error) }
                tokens.append(.quotedSymbol(try lexQuotedSymbol(bytes, index: &i, budget: &budget)))
                continue
            }
            if b == 0x22 {
                do { try budget.consumeSteps(operation: "SMTLibParser.lex") } catch { throw .limit(error) }
                tokens.append(.stringLit(try lexStringLiteral(bytes, index: &i, budget: &budget)))
                continue
            }
            do { try budget.consumeSteps(operation: "SMTLibParser.lex") } catch { throw .limit(error) }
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

    private static func lexQuotedSymbol(_ bytes: [UInt8], index i: inout Int, budget: inout Budget) throws(SATError)
        -> String
    {
        i += 1
        let start = i
        let n = bytes.count
        while i < n && bytes[i] != 0x7C {
            if bytes[i] == 0x5C { throw .parseError("backslash is forbidden inside SMT-LIB2 |quoted symbol|") }
            if (i - start) & 0xFF == 0 {
                do { try budget.consumeSteps(operation: "SMTLibParser.lexQuoted") } catch { throw .limit(error) }
            }
            i += 1
        }
        guard i < n else { throw .parseError("unterminated |quoted symbol|") }
        let s = String(decoding: bytes[start ..< i], as: UTF8.self)
        i += 1
        return s
    }

    private static func lexStringLiteral(_ bytes: [UInt8], index i: inout Int, budget: inout Budget) throws(SATError)
        -> String
    {
        i += 1
        var out: [UInt8] = []
        let n = bytes.count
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

    private static func parseSExprs(_ tokens: [Token], budget: inout Budget) throws(SATError)
        -> (arena: SExprArena, topLevel: [Int])
    {
        var arena = SExprArena()
        arena.nodes.reserveCapacity(tokens.count)
        arena.children.reserveCapacity(tokens.count)
        // Flat child-index stack + frame start offsets: zero nested Swift arrays so deallocation is O(1) stack!
        var itemStack: [Int] = []
        itemStack.reserveCapacity(tokens.count)
        var frameStarts: [Int] = [0]
        for tok in tokens {
            do { try budget.consumeSteps(operation: "SMTLibParser.parseSExprs") } catch { throw .limit(error) }
            switch tok {
                case .lParen:
                    frameStarts.append(itemStack.count)
                case .rParen:
                    guard frameStarts.count > 1, let start = frameStarts.popLast() else {
                        throw .parseError("unmatched `)` in SMT-LIB2 input")
                    }
                    let slice = Array(itemStack[start ..< itemStack.count])
                    itemStack.removeSubrange(start ..< itemStack.count)
                    itemStack.append(arena.addList(slice))
                case .atom(let s):
                    itemStack.append(arena.add(.atom(s)))
                case .quotedSymbol(let s):
                    itemStack.append(arena.add(.quotedSymbol(s)))
                case .stringLit(let s):
                    itemStack.append(arena.add(.stringLit(s)))
            }
        }
        guard frameStarts.count == 1 else { throw .parseError("unclosed `(` in SMT-LIB2 input") }
        return (arena, itemStack)
    }
}
