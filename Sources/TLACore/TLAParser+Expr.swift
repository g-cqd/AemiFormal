internal import FormalSupport

extension TLAParser {
    enum ExprOp {
        case binary(TLAExpr.BinaryOp, prec: Int)
        case unary(TLAExpr.UnaryOp)
        case sentinel
    }

    enum ExprContainer {
        case root
        case paren
        case ifCond
        case ifThen(cond: Int)
        case ifElse(cond: Int, thenExpr: Int)
        case set([Int])
        case tuple([Int])
        case record(pairs: [TLAExpr.FieldEntry], currentKey: String)
        case call(name: String, args: [Int])
        case quantifierDomain(isExists: Bool, variable: String)
        case quantifierBody(isExists: Bool, variable: String, domain: Int)
        case cardinality
    }

    struct ExprState {
        var values: [Int] = []
        var ops: [ExprOp] = [.sentinel]
        var containers: [ExprContainer] = [.root]
        var expectingValue = true
    }

    /// Strictly iterative Pratt expression parser using explicit frames (zero recursion).
    mutating func parseExpression() throws(TLAError) -> Int {
        var st = ExprState()
        while true {
            do {
                try budget.consumeSteps(operation: "TLAParser.parseExpression")
                try budget.checkDepth(st.containers.count + st.ops.count, operation: "TLAParser.parseExpression")
            } catch { throw .limit(error) }

            if st.expectingValue {
                try parsePrefixToken(&st)
                continue
            }
            if current.kind == .dot {
                _ = advance()
                guard case .identifier(let field) = current.kind, let base = st.values.popLast() else {
                    throw .parseError(range: current.range, message: "expected field name after `.`")
                }
                _ = advance()
                st.values.append(try alloc(.fieldAccess(base, field)))
                continue
            }
            if st.containers.count == 1, isNextDefinitionStart() {
                try reduceOps(minPrec: 0, &st)
                guard let out = st.values.popLast() else {
                    throw .parseError(range: current.range, message: "empty expression")
                }
                return out
            }
            if let (binOp, prec) = Self.binaryOperator(for: current.kind) {
                _ = advance()
                try reduceOps(minPrec: prec, &st)
                st.ops.append(.binary(binOp, prec: prec))
                st.expectingValue = true
                continue
            }
            try reduceOps(minPrec: 0, &st)
            guard let expr = st.values.popLast() else {
                throw .parseError(range: current.range, message: "missing expression value")
            }
            if let finished = try closeContainer(expr: expr, &st) { return finished }
        }
    }

    private mutating func reduceOps(minPrec: Int, _ st: inout ExprState) throws(TLAError) {
        while let top = st.ops.last {
            switch top {
                case .sentinel:
                    return
                case .unary(let u):
                    st.ops.removeLast()
                    guard let val = st.values.popLast() else {
                        throw .parseError(range: current.range, message: "missing unary operand")
                    }
                    st.values.append(try alloc(.unary(u, val)))
                case .binary(let b, let prec):
                    guard prec >= minPrec else { return }
                    st.ops.removeLast()
                    guard let rhs = st.values.popLast(), let lhs = st.values.popLast() else {
                        throw .parseError(range: current.range, message: "missing binary operand")
                    }
                    st.values.append(try alloc(.binary(b, lhs, rhs)))
            }
        }
    }

    private mutating func parsePrefixToken(_ st: inout ExprState) throws(TLAError) {
        if current.kind == .and || current.kind == .or { _ = advance() }
        switch current.kind {
            case .keyword("TRUE"), .keyword("FALSE"), .integer, .string, .identifier:
                try parseAtomicPrefix(&st)
            case .not:
                _ = advance()
                st.ops.append(.unary(.not))
            case .minus:
                _ = advance()
                st.ops.append(.unary(.negate))
            case .keyword("UNCHANGED"):
                _ = advance()
                st.values.append(try parseUnchanged())
                st.expectingValue = false
            default:
                try parseCompoundPrefix(&st)
        }
    }

    private mutating func parseAtomicPrefix(_ st: inout ExprState) throws(TLAError) {
        switch current.kind {
            case .keyword("TRUE"):
                _ = advance()
                st.values.append(try alloc(.bool(true)))
                st.expectingValue = false
            case .keyword("FALSE"):
                _ = advance()
                st.values.append(try alloc(.bool(false)))
                st.expectingValue = false
            case .integer(let n):
                _ = advance()
                st.values.append(try alloc(.int(n)))
                st.expectingValue = false
            case .string(let s):
                _ = advance()
                st.values.append(try alloc(.string(s)))
                st.expectingValue = false
            case .identifier(let name):
                _ = advance()
                if current.kind == .prime {
                    _ = advance()
                    st.values.append(try alloc(.primed(name)))
                    st.expectingValue = false
                } else if current.kind == .lParen {
                    _ = advance()
                    if current.kind == .rParen {
                        _ = advance()
                        st.values.append(try alloc(.call(name, [])))
                        st.expectingValue = false
                    } else {
                        st.ops.append(.sentinel)
                        st.containers.append(.call(name: name, args: []))
                    }
                } else {
                    st.values.append(try alloc(.ident(name)))
                    st.expectingValue = false
                }
            default:
                throw .parseError(range: current.range, message: "unexpected atomic token")
        }
    }

    private mutating func parseCompoundPrefix(_ st: inout ExprState) throws(TLAError) {
        switch current.kind {
            case .keyword("Cardinality"):
                _ = advance()
                guard current.kind == .lParen else {
                    throw .parseError(range: current.range, message: "expected `(` after Cardinality")
                }
                _ = advance()
                st.ops.append(.sentinel)
                st.containers.append(.cardinality)
            case .keyword("IF"):
                _ = advance()
                st.ops.append(.sentinel)
                st.containers.append(.ifCond)
            case .exists, .forall:
                let isExists = current.kind == .exists
                _ = advance()
                guard case .identifier(let variable) = current.kind else {
                    throw .parseError(range: current.range, message: "expected bound variable")
                }
                _ = advance()
                guard current.kind == .mem else {
                    throw .parseError(range: current.range, message: "expected `\\in` in quantifier")
                }
                _ = advance()
                st.ops.append(.sentinel)
                st.containers.append(.quantifierDomain(isExists: isExists, variable: variable))
            case .lParen:
                _ = advance()
                st.ops.append(.sentinel)
                st.containers.append(.paren)
            case .lBrace:
                _ = advance()
                if current.kind == .rBrace {
                    _ = advance()
                    st.values.append(try alloc(.setLiteral([])))
                    st.expectingValue = false
                } else {
                    st.ops.append(.sentinel)
                    st.containers.append(.set([]))
                }
            case .lAngle:
                _ = advance()
                if current.kind == .rAngle {
                    _ = advance()
                    st.values.append(try alloc(.tupleLiteral([])))
                    st.expectingValue = false
                } else {
                    st.ops.append(.sentinel)
                    st.containers.append(.tuple([]))
                }
            case .lBracket:
                _ = advance()
                guard case .identifier(let key) = current.kind else {
                    throw .parseError(range: current.range, message: "expected record field")
                }
                _ = advance()
                guard current.kind == .mapsTo else {
                    throw .parseError(range: current.range, message: "expected `|->`")
                }
                _ = advance()
                st.ops.append(.sentinel)
                st.containers.append(.record(pairs: [], currentKey: key))
            default:
                throw .parseError(range: current.range, message: "expected expression, found `\(current.kind)`")
        }
    }
}
