internal import AemiJSONEngine
internal import FormalSupport

extension LeanExportParser {
    /// Single-pass `forEachMember` NDJSON object dispatch (eliminates O(k) repeated key scans per line).
    static func parseNDJSONObject(
        _ root: JSON,
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        guard root.isObject else { throw .parseError(line: line, message: "expected JSON object") }
        var idKind: UInt8 = 0  // 1=in, 2=il, 3=ie
        var idValue = -1
        var payloadKey = ""
        var payloadNode: JSON?
        var isMeta = false

        root.forEachMember { key, val in
            switch key {
                case "meta": isMeta = true
                case "in":
                    idKind = 1
                    idValue = val.int ?? -1
                case "il":
                    idKind = 2
                    idValue = val.int ?? -1
                case "ie":
                    idKind = 3
                    idValue = val.int ?? -1
                default:
                    payloadKey = key
                    payloadNode = val
            }
        }
        if isMeta { return }
        guard let payload = payloadNode else {
            throw .parseError(line: line, message: "empty or unrecognized NDJSON record")
        }
        switch idKind {
            case 1 where idValue >= 0:
                try parseNDJSONName(key: payloadKey, value: payload, id: idValue, line: line, state: &state)
            case 2 where idValue >= 0:
                try parseNDJSONLevel(
                    key: payloadKey,
                    value: payload,
                    id: idValue,
                    line: line,
                    state: &state,
                    budget: &budget
                )
            case 3 where idValue >= 0:
                try parseNDJSONExpr(
                    key: payloadKey,
                    value: payload,
                    id: idValue,
                    line: line,
                    state: &state,
                    budget: &budget
                )
            default:
                try parseNDJSONDecl(key: payloadKey, value: payload, line: line, state: &state)
        }
    }

    private static func parseNDJSONExpr(
        key: String,
        value: JSON,
        id: Int,
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        switch key {
            case "bvar":
                guard let idx = value.int, idx >= 0 else { throw .parseError(line: line, message: "malformed bvar") }
                state.setExpr(id, try state.env.appendParsedExpr(.bvar(idx), budget: &budget))
            case "sort":
                guard let sortLvl = value.int, let lvl = state.level(sortLvl) else {
                    throw .parseError(line: line, message: "unknown level index in sort")
                }
                state.setExpr(id, try state.env.appendParsedExpr(.sort(level: lvl), budget: &budget))
            case "const":
                var nameIdx = -1
                var usNode: JSON?
                value.forEachMember { k, v in
                    if k == "name" { nameIdx = v.int ?? -1 } else if k == "us" { usNode = v }
                }
                guard let name = state.name(nameIdx) else {
                    throw .parseError(line: line, message: "malformed NDJSON Expr.const")
                }
                let us: [Int] = if let usNode { try parseNDJSONLevels(usNode, line: line, state: state) } else { [] }
                state.setExpr(id, try state.env.appendParsedExpr(.const(name: name, levels: us), budget: &budget))
            case "app":
                var fnIdx = -1
                var argIdx = -1
                value.forEachMember { k, v in
                    if k == "fn" { fnIdx = v.int ?? -1 } else if k == "arg" { argIdx = v.int ?? -1 }
                }
                guard let fn = state.expr(fnIdx), let arg = state.expr(argIdx) else {
                    throw .parseError(line: line, message: "malformed NDJSON Expr.app")
                }
                state.setExpr(id, try state.env.appendParsedExpr(.app(fn: fn, arg: arg), budget: &budget))
            case "lam", "forallE":
                try parseNDJSONBinder(value, isLam: key == "lam", id: id, line: line, state: &state, budget: &budget)
            default:
                try parseNDJSONExprExtended(key: key, value: value, id: id, line: line, state: &state, budget: &budget)
        }
    }

    private static func parseNDJSONExprExtended(
        key: String,
        value: JSON,
        id: Int,
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        switch key {
            case "letE":
                var nameIdx = -1
                var typeIdx = -1
                var valIdx = -1
                var bodyIdx = -1
                value.forEachMember { k, v in
                    switch k {
                        case "name": nameIdx = v.int ?? -1
                        case "type": typeIdx = v.int ?? -1
                        case "value": valIdx = v.int ?? -1
                        case "body": bodyIdx = v.int ?? -1
                        default: break
                    }
                }
                guard let name = state.name(nameIdx), let type = state.expr(typeIdx),
                    let val = state.expr(valIdx), let body = state.expr(bodyIdx)
                else { throw .parseError(line: line, message: "malformed NDJSON Expr.letE") }
                state.setExpr(
                    id,
                    try state.env.appendParsedExpr(
                        .letE(name: name, type: type, value: val, body: body),
                        budget: &budget
                    )
                )
            case "proj":
                var typeIdx = -1
                var fieldIdx = -1
                var structIdx = -1
                value.forEachMember { k, v in
                    switch k {
                        case "typeName": typeIdx = v.int ?? -1
                        case "idx": fieldIdx = v.int ?? -1
                        case "struct": structIdx = v.int ?? -1
                        default: break
                    }
                }
                guard let typeName = state.name(typeIdx), fieldIdx >= 0, let structExpr = state.expr(structIdx) else {
                    throw .parseError(line: line, message: "malformed NDJSON Expr.proj")
                }
                state.setExpr(
                    id,
                    try state.env.appendParsedExpr(
                        .proj(typeName: typeName, index: fieldIdx, structExpr: structExpr),
                        budget: &budget
                    )
                )
            case "natVal":
                guard let natStr = value.string, let val = BigNat(decimalString: natStr) else {
                    throw .parseError(line: line, message: "malformed NDJSON natVal")
                }
                state.setExpr(id, try state.env.appendParsedExpr(.litNat(val), budget: &budget))
            case "strVal":
                guard let strVal = value.string else { throw .parseError(line: line, message: "malformed strVal") }
                state.setExpr(id, try state.env.appendParsedExpr(.litStr(strVal), budget: &budget))
            case "mdata":
                guard let inner = value["expr"].int.flatMap({ state.expr($0) }) else {
                    throw .parseError(line: line, message: "malformed NDJSON mdata")
                }
                state.setExpr(id, inner)
            default:
                throw .parseError(line: line, message: "unknown NDJSON expr record `\(key)`")
        }
    }

    private static func parseNDJSONBinder(
        _ obj: JSON,
        isLam: Bool,
        id: Int,
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        var nameIdx = -1
        var domainIdx = -1
        var bodyIdx = -1
        var info: LeanExpr.BinderInfo?
        obj.forEachMember { k, v in
            switch k {
                case "name": nameIdx = v.int ?? -1
                case "type": domainIdx = v.int ?? -1
                case "body": bodyIdx = v.int ?? -1
                case "binderInfo": info = parseNDJSONBinderInfo(v)
                default: break
            }
        }
        guard let name = state.name(nameIdx), let domain = state.expr(domainIdx),
            let body = state.expr(bodyIdx), let info
        else { throw .parseError(line: line, message: "malformed NDJSON binder expression") }
        let expr: LeanExpr =
            isLam
            ? .lam(name: name, domain: domain, body: body, info: info)
            : .forallE(name: name, domain: domain, body: body, info: info)
        state.setExpr(id, try state.env.appendParsedExpr(expr, budget: &budget))
    }

    private static func parseNDJSONBinderInfo(_ node: JSON) -> LeanExpr.BinderInfo? {
        if node.utf8Equals("default") { return .default }
        if node.utf8Equals("implicit") { return .implicit }
        if node.utf8Equals("strictImplicit") { return .strictImplicit }
        if node.utf8Equals("instImplicit") { return .instImplicit }
        return nil
    }
}
