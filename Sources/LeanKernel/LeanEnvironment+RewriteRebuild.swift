internal import FormalSupport

extension LeanEnvironment {
    mutating func rebuildRewrite(
        _ frame: RewriteFrame,
        results: inout [Int],
        memo: inout [UInt64: Int]?,
        budget: inout Budget
    ) throws(LeanError) {
        switch frame {
            case .visit: break
            case .buildApp(let origID, let depth, let origFn, let origArg):
                guard let arg = results.popLast(), let fn = results.popLast() else {
                    throw .invalidIndex(kind: "expr", index: 0)
                }
                let out =
                    (fn == origFn && arg == origArg) ? origID : try internExpr(.app(fn: fn, arg: arg), budget: &budget)
                memo?[Self.rewriteMemoKey(id: origID, depth: depth)] = out
                results.append(out)
            case .buildLam(let origID, let depth, let name, let origDom, let origBody, let info):
                guard let body = results.popLast(), let domain = results.popLast() else {
                    throw .invalidIndex(kind: "expr", index: 0)
                }
                let out =
                    (domain == origDom && body == origBody)
                    ? origID : try internExpr(.lam(name: name, domain: domain, body: body, info: info), budget: &budget)
                memo?[Self.rewriteMemoKey(id: origID, depth: depth)] = out
                results.append(out)
            case .buildForall(let origID, let depth, let name, let origDom, let origBody, let info):
                guard let body = results.popLast(), let domain = results.popLast() else {
                    throw .invalidIndex(kind: "expr", index: 0)
                }
                let out =
                    (domain == origDom && body == origBody)
                    ? origID
                    : try internExpr(.forallE(name: name, domain: domain, body: body, info: info), budget: &budget)
                memo?[Self.rewriteMemoKey(id: origID, depth: depth)] = out
                results.append(out)
            case .buildLet(let origID, let depth, let name, let origTy, let origVal, let origBody):
                guard let body = results.popLast(), let value = results.popLast(), let type = results.popLast() else {
                    throw .invalidIndex(kind: "expr", index: 0)
                }
                let out =
                    (type == origTy && value == origVal && body == origBody)
                    ? origID : try internExpr(.letE(name: name, type: type, value: value, body: body), budget: &budget)
                memo?[Self.rewriteMemoKey(id: origID, depth: depth)] = out
                results.append(out)
            case .buildProj(let origID, let depth, let typeName, let index, let origStruct):
                guard let s = results.popLast() else { throw .invalidIndex(kind: "expr", index: 0) }
                let out =
                    s == origStruct
                    ? origID : try internExpr(.proj(typeName: typeName, index: index, structExpr: s), budget: &budget)
                memo?[Self.rewriteMemoKey(id: origID, depth: depth)] = out
                results.append(out)
        }
    }
}
