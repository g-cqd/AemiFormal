internal import FormalSupport

extension TLAParser {
    mutating func closeContainer(expr: Int, _ st: inout ExprState) throws(TLAError) -> Int? {
        guard let container = st.containers.popLast() else { return expr }
        switch container {
            case .root:
                return expr
            case .paren, .cardinality:
                try closeGrouped(container: container, expr: expr, &st)
            case .ifCond, .ifThen, .ifElse:
                try closeIf(container: container, expr: expr, &st)
            case .set, .tuple, .record, .call:
                try closeCollection(container: container, expr: expr, &st)
            case .quantifierDomain(let isExists, let variable):
                guard current.kind == .colon else {
                    throw .parseError(range: current.range, message: "expected `:` after domain")
                }
                _ = advance()
                st.containers.append(.quantifierBody(isExists: isExists, variable: variable, domain: expr))
                st.expectingValue = true
            case .quantifierBody(let isExists, let variable, let domain):
                _ = st.ops.popLast()
                let node: TLAExpr =
                    isExists
                    ? .exists(variable: variable, domain: domain, body: expr)
                    : .forall(variable: variable, domain: domain, body: expr)
                st.values.append(try alloc(node))
        }
        return nil
    }

    private mutating func closeGrouped(container: ExprContainer, expr: Int, _ st: inout ExprState) throws(TLAError) {
        guard current.kind == .rParen else { throw .parseError(range: current.range, message: "expected `)`") }
        _ = advance()
        _ = st.ops.popLast()
        if case .cardinality = container {
            st.values.append(try alloc(.unary(.cardinality, expr)))
        } else {
            st.values.append(expr)
        }
    }

    private mutating func closeIf(container: ExprContainer, expr: Int, _ st: inout ExprState) throws(TLAError) {
        switch container {
            case .ifCond:
                guard current.kind == .keyword("THEN") else {
                    throw .parseError(range: current.range, message: "expected `THEN`")
                }
                _ = advance()
                st.containers.append(.ifThen(cond: expr))
                st.expectingValue = true
            case .ifThen(let cond):
                guard current.kind == .keyword("ELSE") else {
                    throw .parseError(range: current.range, message: "expected `ELSE`")
                }
                _ = advance()
                st.containers.append(.ifElse(cond: cond, thenExpr: expr))
                st.expectingValue = true
            case .ifElse(let cond, let thenExpr):
                _ = st.ops.popLast()
                st.values.append(try alloc(.ifThenElse(cond: cond, thenBranch: thenExpr, elseBranch: expr)))
            default:
                break
        }
    }

    private mutating func closeCollection(container: ExprContainer, expr: Int, _ st: inout ExprState) throws(TLAError) {
        switch container {
            case .set(var elems):
                elems.append(expr)
                if current.kind == .comma {
                    _ = advance()
                    st.containers.append(.set(elems))
                    st.expectingValue = true
                } else if current.kind == .rBrace {
                    _ = advance()
                    _ = st.ops.popLast()
                    st.values.append(try alloc(.setLiteral(elems)))
                } else {
                    throw .parseError(range: current.range, message: "expected `,` or `}`")
                }
            case .tuple(var elems):
                elems.append(expr)
                if current.kind == .comma {
                    _ = advance()
                    st.containers.append(.tuple(elems))
                    st.expectingValue = true
                } else if current.kind == .rAngle {
                    _ = advance()
                    _ = st.ops.popLast()
                    st.values.append(try alloc(.tupleLiteral(elems)))
                } else {
                    throw .parseError(range: current.range, message: "expected `,` or `>>`")
                }
            case .call(let name, var args):
                args.append(expr)
                if current.kind == .comma {
                    _ = advance()
                    st.containers.append(.call(name: name, args: args))
                    st.expectingValue = true
                } else if current.kind == .rParen {
                    _ = advance()
                    _ = st.ops.popLast()
                    st.values.append(try alloc(.call(name, args)))
                } else {
                    throw .parseError(range: current.range, message: "expected `,` or `)`")
                }
            case .record(var pairs, let key):
                pairs.append(TLAExpr.FieldEntry(key: key, expr: expr))
                if current.kind == .comma {
                    _ = advance()
                    guard case .identifier(let nextKey) = current.kind else {
                        throw .parseError(range: current.range, message: "expected record key")
                    }
                    _ = advance()
                    guard current.kind == .mapsTo else {
                        throw .parseError(range: current.range, message: "expected `|->`")
                    }
                    _ = advance()
                    st.containers.append(.record(pairs: pairs, currentKey: nextKey))
                    st.expectingValue = true
                } else if current.kind == .rBracket {
                    _ = advance()
                    _ = st.ops.popLast()
                    st.values.append(try alloc(.recordLiteral(pairs)))
                } else {
                    throw .parseError(range: current.range, message: "expected `,` or `]`")
                }
            default:
                break
        }
    }

    mutating func parseUnchanged() throws(TLAError) -> Int {
        if current.kind == .lAngle {
            _ = advance()
            var vars: [String] = []
            while current.kind != .rAngle {
                guard case .identifier(let v) = current.kind else {
                    throw .parseError(range: current.range, message: "expected variable")
                }
                vars.append(v)
                _ = advance()
                if current.kind == .comma { _ = advance() }
            }
            _ = advance()
            return try alloc(.unchanged(vars))
        }
        guard case .identifier(let v) = current.kind else {
            throw .parseError(range: current.range, message: "expected variable")
        }
        _ = advance()
        return try alloc(.unchanged([v]))
    }

    func isNextDefinitionStart() -> Bool {
        guard case .identifier = current.kind else { return false }
        if peek(1).kind == .define { return true }
        if peek(1).kind == .lParen {
            var k = 2
            while k < 32 {
                let kind = peek(k).kind
                if kind == .rParen { return peek(k + 1).kind == .define }
                if kind == .eof { return false }
                k += 1
            }
        }
        return false
    }

    static func binaryOperator(for kind: TLAToken.Kind) -> (TLAExpr.BinaryOp, Int)? {
        switch kind {
            case .iff: (.iff, 1)
            case .implies: (.implies, 2)
            case .or: (.or, 3)
            case .and: (.and, 4)
            case .eq: (.eq, 5)
            case .neq: (.neq, 5)
            case .lt: (.lt, 5)
            case .le: (.le, 5)
            case .gt: (.gt, 5)
            case .ge: (.ge, 5)
            case .mem: (.mem, 5)
            case .notMem: (.notMem, 5)
            case .subseteq: (.subseteq, 5)
            case .union: (.union, 6)
            case .intersect: (.intersect, 6)
            case .setMinus: (.setMinus, 6)
            case .dotDot: (.range, 7)
            case .plus: (.add, 8)
            case .minus: (.sub, 8)
            case .star: (.mul, 9)
            case .div: (.div, 9)
            case .mod: (.mod, 9)
            default: nil
        }
    }
}
