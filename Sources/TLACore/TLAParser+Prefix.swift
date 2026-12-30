internal import FormalSupport

extension TLAParser {
    mutating func parsePrefixToken(_ st: inout ExprState) throws(TLAError) {
        if current.kind == .and || current.kind == .or {
            let col = column(of: current)
            let op: TLAExpr.BinaryOp = current.kind == .and ? .and : .or
            _ = advance()
            st.ops.append(.sentinel)
            st.containers.append(.bulletList(col: col, op: op, items: []))
            return
        }
        switch current.kind {
            case .keyword("TRUE"), .keyword("FALSE"), .integer, .string, .identifier:
                try parseAtomicPrefix(&st)
            case .not:
                _ = advance()
                st.ops.append(.unary(.not))
            case .minus:
                _ = advance()
                st.ops.append(.unary(.negate))
            case .keyword("DOMAIN"):
                _ = advance()
                st.ops.append(.unary(.domain))
            case .keyword("UNION"):
                _ = advance()
                st.ops.append(.unary(.bigUnion))
            case .keyword("SUBSET"):
                _ = advance()
                st.ops.append(.unary(.subset))
            case .keyword("UNCHANGED"):
                _ = advance()
                st.values.append(try parseUnchanged())
                st.expectingValue = false
            case .lBracket:
                try parseBracketPrefix(&st)
            case .box:
                _ = advance()
                guard current.kind == .lBracket else {
                    throw .parseError(range: current.range, message: "expected `[` after `[]`")
                }
                _ = advance()
                st.ops.append(.sentinel)
                st.containers.append(.boxActionBody)
            default:
                try parseCompoundPrefix(&st)
        }
    }

    private mutating func parseBracketPrefix(_ st: inout ExprState) throws(TLAError) {
        _ = advance()
        if case .identifier(let v) = current.kind, peek(1).kind == .mem {
            _ = advance()
            _ = advance()
            st.ops.append(.sentinel)
            st.containers.append(.funcDomain(variable: v))
            return
        }
        if case .identifier(let fnName) = current.kind, peek(1).kind == .keyword("EXCEPT") {
            _ = advance()
            _ = advance()
            guard current.kind == .bang, peek(1).kind == .lBracket else {
                throw .parseError(range: current.range, message: "expected `![key]` after EXCEPT")
            }
            _ = advance()
            _ = advance()
            st.ops.append(.sentinel)
            st.containers.append(.funcExceptKey(base: try alloc(.ident(fnName))))
            return
        }
        if case .identifier(let key) = current.kind, peek(1).kind == .mapsTo {
            _ = advance()
            _ = advance()
            st.ops.append(.sentinel)
            st.containers.append(.record(pairs: [], currentKey: key))
            return
        }
        st.ops.append(.sentinel)
        st.containers.append(.funcSetDomain)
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
                let col = column(of: current)
                _ = advance()
                st.ops.append(.sentinel)
                st.containers.append(.ifCond(col: col))
            case .keyword("LET"):
                let col = column(of: current)
                _ = advance()
                guard case .identifier(let name) = current.kind, peek(1).kind == .define else {
                    throw .parseError(range: current.range, message: "expected `name == expr` after LET")
                }
                _ = advance()
                _ = advance()
                st.ops.append(.sentinel)
                st.containers.append(.letVal(col: col, name: name))
            case .keyword("CASE"):
                try parseCasePrefix(&st)
            case .exists, .forall, .keyword("CHOOSE"):
                try parseQuantifierPrefix(&st)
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
                } else if case .identifier(let v) = current.kind, peek(1).kind == .mem {
                    _ = advance()
                    _ = advance()
                    st.ops.append(.sentinel)
                    st.containers.append(.setFilterDomain(variable: v))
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
            default:
                throw .parseError(range: current.range, message: "expected expression, found `\(current.kind)`")
        }
    }

    private mutating func parseQuantifierPrefix(_ st: inout ExprState) throws(TLAError) {
        let col = column(of: current)
        let qKind: QuantifierKind =
            switch current.kind {
                case .exists: .exists
                case .forall: .forall
                default: .choose
            }
        _ = advance()
        var variables: [String] = []
        guard case .identifier(let firstVar) = current.kind else {
            throw .parseError(range: current.range, message: "expected bound variable")
        }
        variables.append(firstVar)
        _ = advance()
        while qKind != .choose, current.kind == .comma {
            _ = advance()
            guard case .identifier(let nextVar) = current.kind else {
                throw .parseError(range: current.range, message: "expected bound variable after `,`")
            }
            variables.append(nextVar)
            _ = advance()
        }
        guard current.kind == .mem else {
            throw .parseError(range: current.range, message: "expected `\\in`")
        }
        _ = advance()
        st.ops.append(.sentinel)
        st.containers.append(.quantifierDomain(col: col, kind: qKind, variables: variables))
    }

    private mutating func parseCasePrefix(_ st: inout ExprState) throws(TLAError) {
        let col = column(of: current)
        _ = advance()
        st.ops.append(.sentinel)
        if current.kind == .keyword("OTHER") {
            _ = advance()
            guard current.kind == .arrow else {
                throw .parseError(range: current.range, message: "expected `->` after OTHER")
            }
            _ = advance()
            st.containers.append(.caseBody(col: col, arms: [], cond: nil))
        } else {
            st.containers.append(.caseCond(col: col, arms: []))
        }
    }
}
