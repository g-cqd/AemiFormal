internal import AemiJSONEngine
internal import FormalSupport

extension LeanExportParser {
    /// Zero-String-allocation single-pass `forEachMemberUTF8` NDJSON object dispatch.
    static func parseNDJSONObject(
        _ root: JSON,
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        guard root.isObject else { throw .parseError(line: line, message: "expected JSON object") }
        var idKind: UInt8 = 0  // 1=in, 2=il, 3=ie
        var idValue = -1
        var payloadKind: NDJSONPayloadKind = .unknown
        var payloadNode: JSON?
        var isMeta = false

        root.forEachMemberUTF8 { key, val in
            if key.count == 2 && key[0] == 0x69 {
                if key[1] == 0x6E {  // "in"
                    idKind = 1
                    idValue = val.int ?? -1
                    return
                }
                if key[1] == 0x6C {  // "il"
                    idKind = 2
                    idValue = val.int ?? -1
                    return
                }
                if key[1] == 0x65 {  // "ie"
                    idKind = 3
                    idValue = val.int ?? -1
                    return
                }
            }
            if keyEquals(key, "meta") {
                isMeta = true
                return
            }
            payloadKind = classifyPayloadKey(key)
            payloadNode = val
        }
        if isMeta { return }
        guard let payload = payloadNode else {
            throw .parseError(line: line, message: "empty or unrecognized NDJSON record")
        }
        switch idKind {
            case 1 where idValue >= 0:
                try parseNDJSONName(kind: payloadKind, value: payload, id: idValue, line: line, state: &state)
            case 2 where idValue >= 0:
                try parseNDJSONLevel(
                    kind: payloadKind,
                    value: payload,
                    id: idValue,
                    line: line,
                    state: &state,
                    budget: &budget
                )
            case 3 where idValue >= 0:
                try parseNDJSONExpr(
                    kind: payloadKind,
                    value: payload,
                    id: idValue,
                    line: line,
                    state: &state,
                    budget: &budget
                )
            default:
                try parseNDJSONDecl(kind: payloadKind, value: payload, line: line, state: &state)
        }
    }

    private static func parseNDJSONExpr(
        kind: NDJSONPayloadKind,
        value: JSON,
        id: Int,
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        switch kind {
            case .bvar:
                guard let idx = value.int, idx >= 0 else { throw .parseError(line: line, message: "malformed bvar") }
                try state.setExpr(id, try state.env.appendParsedExpr(.bvar(idx), budget: &budget), line: line)
            case .sort:
                guard let sortLvl = value.int, let lvl = state.level(sortLvl) else {
                    throw .parseError(line: line, message: "unknown level index in sort")
                }
                try state.setExpr(id, try state.env.appendParsedExpr(.sort(level: lvl), budget: &budget), line: line)
            case .const:
                var nameIdx = -1
                var usNode: JSON?
                value.forEachMemberUTF8 { k, v in
                    if keyEquals(k, "name") { nameIdx = v.int ?? -1 } else if keyEquals(k, "us") { usNode = v }
                }
                guard let name = state.name(nameIdx) else { throw .parseError(line: line, message: "malformed const") }
                let us: [Int] = if let usNode { try parseNDJSONLevels(usNode, line: line, state: state) } else { [] }
                let exprID = try state.env.appendParsedExpr(.const(name: name, levels: us), budget: &budget)
                try state.setExpr(id, exprID, line: line)
            case .app:
                var fnIdx = -1
                var argIdx = -1
                value.forEachMemberUTF8 { k, v in
                    if keyEquals(k, "fn") { fnIdx = v.int ?? -1 } else if keyEquals(k, "arg") { argIdx = v.int ?? -1 }
                }
                guard let fn = state.expr(fnIdx), let arg = state.expr(argIdx) else {
                    throw .parseError(line: line, message: "malformed NDJSON Expr.app")
                }
                try state.setExpr(
                    id,
                    try state.env.appendParsedExpr(.app(fn: fn, arg: arg), budget: &budget),
                    line: line
                )
            case .lam, .forallE:
                try parseNDJSONBinder(value, isLam: kind == .lam, id: id, line: line, state: &state, budget: &budget)
            default:
                try parseNDJSONExprExtended(
                    kind: kind,
                    value: value,
                    id: id,
                    line: line,
                    state: &state,
                    budget: &budget
                )
        }
    }

    private static func parseNDJSONExprExtended(
        kind: NDJSONPayloadKind,
        value: JSON,
        id: Int,
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        switch kind {
            case .letE:
                var nameIdx = -1
                var typeIdx = -1
                var valIdx = -1
                var bodyIdx = -1
                value.forEachMemberUTF8 { k, v in
                    if keyEquals(k, "name") {
                        nameIdx = v.int ?? -1
                    } else if keyEquals(k, "type") {
                        typeIdx = v.int ?? -1
                    } else if keyEquals(k, "value") {
                        valIdx = v.int ?? -1
                    } else if keyEquals(k, "body") {
                        bodyIdx = v.int ?? -1
                    }
                }
                guard let name = state.name(nameIdx), let type = state.expr(typeIdx),
                    let val = state.expr(valIdx), let body = state.expr(bodyIdx)
                else { throw .parseError(line: line, message: "malformed NDJSON Expr.letE") }
                try state.setExpr(
                    id,
                    try state.env.appendParsedExpr(
                        .letE(name: name, type: type, value: val, body: body),
                        budget: &budget
                    ),
                    line: line
                )
            case .proj:
                var typeIdx = -1
                var fieldIdx = -1
                var structIdx = -1
                value.forEachMemberUTF8 { k, v in
                    if keyEquals(k, "typeName") {
                        typeIdx = v.int ?? -1
                    } else if keyEquals(k, "idx") {
                        fieldIdx = v.int ?? -1
                    } else if keyEquals(k, "struct") {
                        structIdx = v.int ?? -1
                    }
                }
                guard let typeName = state.name(typeIdx), fieldIdx >= 0, let structExpr = state.expr(structIdx) else {
                    throw .parseError(line: line, message: "malformed NDJSON Expr.proj")
                }
                try state.setExpr(
                    id,
                    try state.env.appendParsedExpr(
                        .proj(typeName: typeName, index: fieldIdx, structExpr: structExpr),
                        budget: &budget
                    ),
                    line: line
                )
            case .natVal:
                guard let natStr = value.string, let val = BigNat(decimalString: natStr) else {
                    throw .parseError(line: line, message: "malformed NDJSON natVal")
                }
                try state.setExpr(id, try state.env.appendParsedExpr(.litNat(val), budget: &budget), line: line)
            case .strVal:
                guard let strVal = value.string else { throw .parseError(line: line, message: "malformed strVal") }
                try state.setExpr(id, try state.env.appendParsedExpr(.litStr(strVal), budget: &budget), line: line)
            case .mdata:
                guard let inner = value["expr"].int.flatMap({ state.expr($0) }) else {
                    throw .parseError(line: line, message: "malformed NDJSON mdata")
                }
                try state.setExpr(id, inner, line: line)
            default:
                throw .parseError(line: line, message: "unknown NDJSON expr record")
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
        obj.forEachMemberUTF8 { k, v in
            if keyEquals(k, "name") {
                nameIdx = v.int ?? -1
            } else if keyEquals(k, "type") {
                domainIdx = v.int ?? -1
            } else if keyEquals(k, "body") {
                bodyIdx = v.int ?? -1
            } else if keyEquals(k, "binderInfo") {
                info = parseNDJSONBinderInfo(v)
            }
        }
        guard let name = state.name(nameIdx), let domain = state.expr(domainIdx),
            let body = state.expr(bodyIdx), let info
        else { throw .parseError(line: line, message: "malformed NDJSON binder expression") }
        let expr: LeanExpr =
            isLam
            ? .lam(name: name, domain: domain, body: body, info: info)
            : .forallE(name: name, domain: domain, body: body, info: info)
        try state.setExpr(id, try state.env.appendParsedExpr(expr, budget: &budget), line: line)
    }

    private static func parseNDJSONBinderInfo(_ node: JSON) -> LeanExpr.BinderInfo? {
        if node.utf8Equals("default") { return .default }
        if node.utf8Equals("implicit") { return .implicit }
        if node.utf8Equals("strictImplicit") { return .strictImplicit }
        if node.utf8Equals("instImplicit") { return .instImplicit }
        return nil
    }
}
