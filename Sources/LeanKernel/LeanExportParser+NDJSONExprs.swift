internal import AemiJSONEngine
internal import FormalSupport

extension LeanExportParser {
    static func parseNDJSONExpr(
        _ root: JSON,
        id: Int,
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        if let bvar = root["bvar"].int, bvar >= 0 {
            state.setExpr(id, try state.env.internExpr(.bvar(bvar), budget: &budget))
            return
        }
        if let sortLvl = root["sort"].int {
            guard let lvl = state.level(sortLvl) else {
                throw .parseError(line: line, message: "unknown level index in sort")
            }
            state.setExpr(id, try state.env.internExpr(.sort(level: lvl), budget: &budget))
            return
        }
        let constObj = root["const"]
        if constObj.isObject {
            guard let nameIdx = constObj["name"].int, let name = state.name(nameIdx) else {
                throw .parseError(line: line, message: "malformed NDJSON Expr.const")
            }
            let us = try parseNDJSONLevels(constObj["us"], line: line, state: state)
            state.setExpr(id, try state.env.internExpr(.const(name: name, levels: us), budget: &budget))
            return
        }
        let appObj = root["app"]
        if appObj.isObject {
            guard let fn = appObj["fn"].int.flatMap({ state.expr($0) }),
                let arg = appObj["arg"].int.flatMap({ state.expr($0) })
            else { throw .parseError(line: line, message: "malformed NDJSON Expr.app") }
            state.setExpr(id, try state.env.internExpr(.app(fn: fn, arg: arg), budget: &budget))
            return
        }
        try parseNDJSONExprExtended(root, id: id, line: line, state: &state, budget: &budget)
    }

    private static func parseNDJSONExprExtended(
        _ root: JSON,
        id: Int,
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        let lamObj = root["lam"]
        if lamObj.isObject {
            try parseNDJSONBinder(lamObj, isLam: true, id: id, line: line, state: &state, budget: &budget)
            return
        }
        let forallObj = root["forallE"]
        if forallObj.isObject {
            try parseNDJSONBinder(forallObj, isLam: false, id: id, line: line, state: &state, budget: &budget)
            return
        }
        let letObj = root["letE"]
        if letObj.isObject {
            guard let nameIdx = letObj["name"].int, let name = state.name(nameIdx),
                let type = letObj["type"].int.flatMap({ state.expr($0) }),
                let value = letObj["value"].int.flatMap({ state.expr($0) }),
                let body = letObj["body"].int.flatMap({ state.expr($0) })
            else { throw .parseError(line: line, message: "malformed NDJSON Expr.letE") }
            state.setExpr(
                id,
                try state.env.internExpr(.letE(name: name, type: type, value: value, body: body), budget: &budget)
            )
            return
        }
        let projObj = root["proj"]
        if projObj.isObject {
            guard let typeIdx = projObj["typeName"].int, let typeName = state.name(typeIdx),
                let fieldIdx = projObj["idx"].int, fieldIdx >= 0,
                let structExpr = projObj["struct"].int.flatMap({ state.expr($0) })
            else { throw .parseError(line: line, message: "malformed NDJSON Expr.proj") }
            state.setExpr(
                id,
                try state.env.internExpr(
                    .proj(typeName: typeName, index: fieldIdx, structExpr: structExpr),
                    budget: &budget
                )
            )
            return
        }
        if let natStr = root["natVal"].string, let val = BigNat(decimalString: natStr) {
            state.setExpr(id, try state.env.internExpr(.litNat(val), budget: &budget))
            return
        }
        if let strVal = root["strVal"].string {
            state.setExpr(id, try state.env.internExpr(.litStr(strVal), budget: &budget))
            return
        }
        let mdataObj = root["mdata"]
        if mdataObj.isObject, let inner = mdataObj["expr"].int.flatMap({ state.expr($0) }) {
            state.setExpr(id, inner)
            return
        }
        throw .parseError(line: line, message: "unknown NDJSON expr record")
    }

    private static func parseNDJSONBinder(
        _ obj: JSON,
        isLam: Bool,
        id: Int,
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        guard let nameIdx = obj["name"].int, let name = state.name(nameIdx),
            let domain = obj["type"].int.flatMap({ state.expr($0) }),
            let body = obj["body"].int.flatMap({ state.expr($0) }),
            let info = parseNDJSONBinderInfo(obj["binderInfo"])
        else { throw .parseError(line: line, message: "malformed NDJSON binder expression") }
        let expr: LeanExpr =
            isLam
            ? .lam(name: name, domain: domain, body: body, info: info)
            : .forallE(name: name, domain: domain, body: body, info: info)
        state.setExpr(id, try state.env.internExpr(expr, budget: &budget))
    }

    private static func parseNDJSONBinderInfo(_ node: JSON) -> LeanExpr.BinderInfo? {
        if node.utf8Equals("default") { return .default }
        if node.utf8Equals("implicit") { return .implicit }
        if node.utf8Equals("strictImplicit") { return .strictImplicit }
        if node.utf8Equals("instImplicit") { return .instImplicit }
        return nil
    }
}
