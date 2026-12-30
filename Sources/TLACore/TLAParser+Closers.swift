internal import FormalSupport

extension TLAParser {
    mutating func closeContainer(expr: Int, _ st: inout ExprState) throws(TLAError) -> Int? {
        guard let container = st.containers.popLast() else { return expr }
        switch container {
            case .root: return expr
            case .paren, .cardinality: try closeGrouped(container: container, expr: expr, &st)
            case .bulletList(let col, let op, var items):
                items.append(expr)
                let matchesOp = (op == .and && current.kind == .and) || (op == .or && current.kind == .or)
                if matchesOp, column(of: current) == col {
                    _ = advance()
                    st.containers.append(.bulletList(col: col, op: op, items: items))
                    st.expectingValue = true
                } else {
                    _ = st.ops.popLast()
                    var combined = items[0]
                    for item in items.dropFirst() {
                        combined = try alloc(.binary(op, combined, item))
                    }
                    st.values.append(combined)
                }
            case .ifCond, .ifThen, .ifElse: try closeIf(container: container, expr: expr, &st)
            case .letVal, .letBody, .caseCond, .caseBody: try closeLetOrCase(container: container, expr: expr, &st)
            case .set, .setFilterDomain, .setFilterPred, .tuple, .record, .call:
                try closeCollection(container: container, expr: expr, &st)
            case .funcDomain, .funcBody, .funcSetDomain, .funcSetCodomain, .funcExceptKey, .funcExceptVal,
                .funcApplyArg, .boxActionBody:
                try closeFunctionForm(container: container, expr: expr, &st)
            case .quantifierDomain(let col, let kind, let variables):
                try closeQuantifierDomain(col: col, kind: kind, variables: variables, domain: expr, &st)
            case .quantifierBody(_, let kind, let variable, let domain):
                _ = st.ops.popLast()
                let node: TLAExpr =
                    switch kind {
                        case .exists: .exists(variable: variable, domain: domain, body: expr)
                        case .forall: .forall(variable: variable, domain: domain, body: expr)
                        case .choose: .choose(variable: variable, domain: domain, body: expr)
                    }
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
            default:
                break
        }
    }

    private mutating func closeQuantifierDomain(
        col: Int,
        kind: QuantifierKind,
        variables: [String],
        domain: Int,
        _ st: inout ExprState
    ) throws(TLAError) {
        if kind != .choose, current.kind == .comma {
            _ = advance()
            for (idx, variable) in variables.enumerated() {
                if idx > 0 { st.ops.append(.sentinel) }
                st.containers.append(.quantifierBody(col: col, kind: kind, variable: variable, domain: domain))
            }
            var nextVars: [String] = []
            guard case .identifier(let firstVar) = current.kind else {
                throw .parseError(range: current.range, message: "expected bound variable after `,`")
            }
            nextVars.append(firstVar)
            _ = advance()
            while current.kind == .comma {
                _ = advance()
                guard case .identifier(let nextVar) = current.kind else {
                    throw .parseError(range: current.range, message: "expected bound variable after `,`")
                }
                nextVars.append(nextVar)
                _ = advance()
            }
            guard current.kind == .mem else {
                throw .parseError(range: current.range, message: "expected `\\in`")
            }
            _ = advance()
            st.ops.append(.sentinel)
            st.containers.append(.quantifierDomain(col: col, kind: kind, variables: nextVars))
            st.expectingValue = true
            return
        }
        guard current.kind == .colon else {
            throw .parseError(range: current.range, message: "expected `:` after domain")
        }
        _ = advance()
        for (idx, variable) in variables.enumerated() {
            if idx > 0 { st.ops.append(.sentinel) }
            st.containers.append(.quantifierBody(col: col, kind: kind, variable: variable, domain: domain))
        }
        st.expectingValue = true
    }

    private mutating func closeLetOrCase(container: ExprContainer, expr: Int, _ st: inout ExprState) throws(TLAError) {
        switch container {
            case .letVal(let col, let name):
                if current.kind == .keyword("IN") {
                    _ = advance()
                    st.containers.append(.letBody(col: col, name: name, value: expr))
                    st.expectingValue = true
                } else if case .identifier(let nextName) = current.kind, peek(1).kind == .define {
                    _ = advance()
                    _ = advance()
                    st.containers.append(.letBody(col: col, name: name, value: expr))
                    st.ops.append(.sentinel)
                    st.containers.append(.letVal(col: col, name: nextName))
                    st.expectingValue = true
                } else {
                    throw .parseError(range: current.range, message: "expected `IN` after LET binding")
                }
            case .letBody(_, let name, let value):
                _ = st.ops.popLast()
                st.values.append(try alloc(.letIn(name: name, value: value, body: expr)))
            case .caseCond(let col, let arms):
                guard current.kind == .arrow else {
                    throw .parseError(range: current.range, message: "expected `->` in CASE arm")
                }
                _ = advance()
                st.containers.append(.caseBody(col: col, arms: arms, cond: expr))
                st.expectingValue = true
            case .caseBody(let col, var arms, let cond):
                arms.append(TLAExpr.CaseArm(condition: cond, body: expr))
                if current.kind == .box {
                    _ = advance()
                    if current.kind == .keyword("OTHER") {
                        _ = advance()
                        guard current.kind == .arrow else {
                            throw .parseError(range: current.range, message: "expected `->` after OTHER")
                        }
                        _ = advance()
                        st.containers.append(.caseBody(col: col, arms: arms, cond: nil))
                    } else {
                        st.containers.append(.caseCond(col: col, arms: arms))
                    }
                    st.expectingValue = true
                } else {
                    _ = st.ops.popLast()
                    st.values.append(try alloc(.caseExpr(arms)))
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
}
