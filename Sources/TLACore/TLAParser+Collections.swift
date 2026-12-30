internal import FormalSupport

extension TLAParser {
    mutating func closeFunctionForm(container: ExprContainer, expr: Int, _ st: inout ExprState) throws(TLAError) {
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
                guard current.kind == .arrow else {
                    throw .parseError(range: current.range, message: "expected `->`")
                }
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
                let updated = try alloc(.funcExcept(base: base, key: key, value: expr))
                if current.kind == .comma {
                    _ = advance()
                    guard current.kind == .bang, peek(1).kind == .lBracket else {
                        throw .parseError(range: current.range, message: "expected `![key]` after `,` in EXCEPT")
                    }
                    _ = advance()
                    _ = advance()
                    st.containers.append(.funcExceptKey(base: updated))
                    st.expectingValue = true
                } else if current.kind == .rBracket {
                    _ = advance()
                    _ = st.ops.popLast()
                    st.values.append(updated)
                } else {
                    throw .parseError(range: current.range, message: "expected `]` after EXCEPT")
                }
            case .funcApplyArg(let base):
                guard current.kind == .rBracket else {
                    throw .parseError(range: current.range, message: "expected `]` in function application")
                }
                _ = advance()
                _ = st.ops.popLast()
                st.values.append(try alloc(.funcApply(funcExpr: base, arg: expr)))
            case .boxActionBody:
                guard current.kind == .rBracket else {
                    throw .parseError(range: current.range, message: "expected `]` in `[][Action]_vars`")
                }
                _ = advance()
                guard case .identifier(let rawVars) = current.kind, rawVars.hasPrefix("_") else {
                    throw .parseError(range: current.range, message: "expected `_vars` after `[][Action]`")
                }
                _ = advance()
                _ = st.ops.popLast()
                st.values.append(try alloc(.boxAction(action: expr, vars: String(rawVars.dropFirst()))))
            default:
                break
        }
    }

    mutating func closeCollection(container: ExprContainer, expr: Int, _ st: inout ExprState) throws(TLAError) {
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
                guard current.kind == .rBrace else {
                    throw .parseError(range: current.range, message: "expected `}`")
                }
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
            default:
                break
        }
    }
}
