public import FormalSupport

/// Strictly iterative parser for TLA+ modules (ADR-0003: zero recursion, explicit stacks + ``Budget``).
public struct TLAParser: Sendable {
    var tokens: [TLAToken]
    var cursor: Int
    var exprs: [TLAExpr]
    var lineMap: LineMap
    var budget: Budget

    public static func parse(_ source: String, budget: inout Budget) throws(TLAError) -> TLAModule {
        let tokens = try TLALexer.lex(source, budget: &budget)
        let map = LineMap(text: source)
        var parser = TLAParser(tokens: tokens, cursor: 0, exprs: [], lineMap: map, budget: budget)
        let module = try parser.parseModule()
        budget = parser.budget
        return module
    }

    func column(of token: TLAToken) -> Int {
        lineMap.position(of: token.range.start).column
    }

    mutating func alloc(_ expr: TLAExpr) throws(TLAError) -> Int {
        do { try budget.checkNodes(exprs.count + 1, operation: "TLAParser.alloc") } catch { throw .limit(error) }
        let id = exprs.count
        exprs.append(expr)
        return id
    }

    var current: TLAToken { tokens[min(cursor, tokens.count - 1)] }

    mutating func advance() -> TLAToken {
        let tok = current
        if cursor + 1 < tokens.count { cursor += 1 }
        return tok
    }

    func peek(_ offset: Int) -> TLAToken {
        tokens[min(cursor + offset, tokens.count - 1)]
    }

    private mutating func parseModule() throws(TLAError) -> TLAModule {
        if current.kind == .moduleHeader { _ = advance() }
        guard case .keyword("MODULE") = current.kind else {
            throw .parseError(range: current.range, message: "expected `MODULE` header")
        }
        _ = advance()
        guard case .identifier(let moduleName) = current.kind else {
            throw .parseError(range: current.range, message: "expected module name")
        }
        _ = advance()
        if current.kind == .moduleHeader { _ = advance() }

        var variables: [String] = []
        var constants: [String] = []
        var definitions: [String: TLAModule.Definition] = [:]

        while current.kind != .eof && current.kind != .moduleEnd {
            do { try budget.consumeSteps(operation: "TLAParser.parseModule") } catch { throw .limit(error) }
            switch current.kind {
                case .keyword("EXTENDS"):
                    _ = advance()
                    _ = try parseIdentifierList()
                case .keyword("VARIABLE"), .keyword("VARIABLES"):
                    _ = advance()
                    variables += try parseIdentifierList()
                case .keyword("CONSTANT"), .keyword("CONSTANTS"):
                    _ = advance()
                    constants += try parseIdentifierList()
                case .identifier(let defName):
                    _ = advance()
                    var params: [String] = []
                    if current.kind == .lParen {
                        _ = advance()
                        if current.kind != .rParen {
                            params = try parseIdentifierList()
                        }
                        guard current.kind == .rParen else {
                            throw .parseError(range: current.range, message: "expected `)` after parameters")
                        }
                        _ = advance()
                    }
                    guard current.kind == .define else {
                        throw .parseError(range: current.range, message: "expected `==` in definition of `\(defName)`")
                    }
                    _ = advance()
                    let body = try parseExpression()
                    definitions[defName] = TLAModule.Definition(name: defName, parameters: params, body: body)
                default:
                    throw .parseError(
                        range: current.range,
                        message: "unexpected token `\(current.kind)` at module top level"
                    )
            }
        }
        return TLAModule(
            name: moduleName,
            variables: variables,
            constants: constants,
            definitions: definitions,
            exprs: exprs
        )
    }

    private mutating func parseIdentifierList() throws(TLAError) -> [String] {
        var names: [String] = []
        guard case .identifier(let first) = current.kind else {
            throw .parseError(range: current.range, message: "expected identifier")
        }
        names.append(first)
        _ = advance()
        while current.kind == .comma {
            _ = advance()
            guard case .identifier(let next) = current.kind else {
                throw .parseError(range: current.range, message: "expected identifier after `,`")
            }
            names.append(next)
            _ = advance()
        }
        return names
    }
}
