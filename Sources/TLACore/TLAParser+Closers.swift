internal import FormalSupport

extension TLAParser {
    mutating func closeContainer(expr: Int, _ st: inout ExprState) throws(TLAError) -> Int? {
        guard let container = st.containers.popLast() else { return expr }
        switch container {
            case .root: return expr
            case .paren, .cardinality: try closeGrouped(container: container, expr: expr, &st)
            case .ifCond, .ifThen, .ifElse: try closeIf(container: container, expr: expr, &st)
            case .set, .setFilterDomain, .setFilterPred, .tuple, .record, .call:
                try closeCollection(container: container, expr: expr, &st)
            case .funcDomain, .funcBody, .funcSetDomain, .funcSetCodomain, .funcExceptKey, .funcExceptVal,
                .funcApplyArg:
                try closeFunctionForm(container: container, expr: expr, &st)
            case .quantifierDomain(let col, let isExists, let variable):
                guard current.kind == .colon else {
                    throw .parseError(range: current.range, message: "expected `:` after domain")
                }
                _ = advance()
                st.containers.append(.quantifierBody(col: col, isExists: isExists, variable: variable, domain: expr))
                st.expectingValue = true
            case .quantifierBody(_, let isExists, let variable, let domain):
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
            case .ifCond(let col):
                guard current.kind == .keyword("THEN") else {
                    throw .parseError(range: current.range, message: "expected `THEN`")
                }
                _ = advance()
                st.containers.append(.ifThen(col: col, cond: expr))
                st.expectingValue = true
            case .ifThen(let col, let cond):
                guard current.kind == .keyword("ELSE") else {
                    throw .parseError(range: current.range, message: "expected `ELSE`")
                }
                _ = advance()
                st.containers.append(.ifElse(col: col, cond: cond, thenExpr: expr))
                st.expectingValue = true
            case .ifElse(_, let cond, let thenExpr):
                _ = st.ops.popLast()
                st.values.append(try alloc(.ifThenElse(cond: cond, thenBranch: thenExpr, elseBranch: expr)))
            default: break
        }
    }

    private mutating func closeFunctionForm(container: ExprContainer, expr: Int, _ st: inout ExprState) throws(TLAError)
    {
        switch container {
            case .funcDomain(let variable):
                guard current.kind == .mapsTo else {
                    throw .parseError(range: current.range, message: "expected `|->`")
                }
                _ = advance()
                st.containers.append(.funcBody(variable: variable, domain: expr))
                st.expectingValue = true
            case .funcBody(let variable, let domain):
                guard current.kind == .rBracket else {
                    throw .parseError(range: current.range, message: "expected `]`")
                }
                _ = advance()
                _ = st.ops.popLast()
                st.values.append(try alloc(.funcLiteral(variable: variable, domain: domain, body: expr)))
            case .funcSetDomain:
                guard current.kind == .arrow else { throw .parseError(range: current.range, message: "expected `->`") }
                _ = advance()
                st.containers.append(.funcSetCodomain(domain: expr))
                st.expectingValue = true
            case .funcSetCodomain(let domain):
                guard current.kind == .rBracket else {
                    throw .parseError(range: current.range, message: "expected `]`")
                }
                _ = advance()
                _ = st.ops.popLast()
                st.values.append(try alloc(.funcSet(domain: domain, codomain: expr)))
            case .funcExceptKey(let base):
                guard current.kind == .rBracket, peek(1).kind == .eq else {
                    throw .parseError(range: current.range, message: "expected `] =` in EXCEPT")
                }
                _ = advance()
                _ = advance()
                st.containers.append(.funcExceptVal(base: base, key: expr))
                st.expectingValue = true
            case .funcExceptVal(let base, let key):
                guard current.kind == .rBracket else {
                    throw .parseError(range: current.range, message: "expected `]` after EXCEPT")
                }
                _ = advance()
                _ = st.ops.popLast()
                st.values.append(try alloc(.funcExcept(base: base, key: key, value: expr)))
            case .funcApplyArg(let base):
                guard current.kind == .rBracket else {
                    throw .parseError(range: current.range, message: "expected `]` in function application")
                }
                _ = advance()
                _ = st.ops.popLast()
                st.values.append(try alloc(.funcApply(funcExpr: base, arg: expr)))
            default: break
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
            case .setFilterDomain(let variable):
                guard current.kind == .colon else {
                    throw .parseError(range: current.range, message: "expected `:` in set comprehension")
                }
                _ = advance()
                st.containers.append(.setFilterPred(variable: variable, domain: expr))
                st.expectingValue = true
            case .setFilterPred(let variable, let domain):
                guard current.kind == .rBrace else { throw .parseError(range: current.range, message: "expected `}`") }
                _ = advance()
                _ = st.ops.popLast()
                st.values.append(try alloc(.setFilter(variable: variable, domain: domain, predicate: expr)))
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
            default: break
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
}
