internal import FormalSupport

extension LeanExportParser {
    private struct RecordLine {
        let id: Int
        let tagLen: Int
        let b2: UInt8
        let tokens: [TokenSlice]
        let line: Int
    }

    static func parseIndexedRecord(
        _ bytes: [UInt8],
        id: Int,
        tokens: [TokenSlice],
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        let tag = tokens[1]
        guard tag.end - tag.start >= 3, bytes[tag.start] == 0x23 else {
            throw .parseError(line: line, message: "malformed export tag")
        }
        let b1 = bytes[tag.start + 1]
        let rec = RecordLine(id: id, tagLen: tag.end - tag.start, b2: bytes[tag.start + 2], tokens: tokens, line: line)

        if b1 == 0x4E && rec.tagLen == 3 && (rec.b2 == 0x53 || rec.b2 == 0x49) {
            guard tokens.count >= 4, let parent = parseInt(bytes, tokens[2]), let parentName = state.name(parent) else {
                throw .parseError(line: line, message: "malformed #NS/#NI record")
            }
            let part = String(decoding: bytes[tokens[3].start ..< tokens[3].end], as: UTF8.self)
            try state.setName(id, parentName.isEmpty ? part : "\(parentName).\(part)", line: line)
            return
        }
        if b1 == 0x55 {
            try parseLevelRecord(bytes, rec: rec, state: &state, budget: &budget)
            return
        }
        if b1 == 0x45 && rec.tagLen == 3 {
            try parseExprRecord(bytes, rec: rec, state: &state, budget: &budget)
            return
        }
        throw .parseError(line: line, message: "unknown export tag")
    }

    private static func parseLevelRecord(
        _ bytes: [UInt8],
        rec: RecordLine,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        let tokens = rec.tokens
        if rec.tagLen == 3 && rec.b2 == 0x53 {
            guard tokens.count >= 3, let inner = parseInt(bytes, tokens[2]).flatMap({ state.level($0) }) else {
                throw .parseError(line: rec.line, message: "malformed #US record")
            }
            try state.setLevel(rec.id, try state.env.appendParsedLevel(.succ(inner), budget: &budget), line: rec.line)
        } else if (rec.tagLen == 3 && rec.b2 == 0x4D) || (rec.tagLen == 4 && rec.b2 == 0x49) {
            guard tokens.count >= 4,
                let a = parseInt(bytes, tokens[2]).flatMap({ state.level($0) }),
                let b = parseInt(bytes, tokens[3]).flatMap({ state.level($0) })
            else { throw .parseError(line: rec.line, message: "malformed #UM/#UIM record") }
            try state.setLevel(
                rec.id,
                try state.env.appendParsedLevel(rec.tagLen == 3 ? .max(a, b) : .imax(a, b), budget: &budget),
                line: rec.line
            )
        } else if rec.tagLen == 3 && rec.b2 == 0x50 {
            guard tokens.count >= 3, let nameIdx = parseInt(bytes, tokens[2]), let paramName = state.name(nameIdx)
            else {
                throw .parseError(line: rec.line, message: "malformed #UP record")
            }
            try state.setLevel(
                rec.id,
                try state.env.appendParsedLevel(.param(paramName), budget: &budget),
                line: rec.line
            )
        } else {
            throw .parseError(line: rec.line, message: "unknown level tag")
        }
    }

    private static func parseExprRecord(
        _ bytes: [UInt8],
        rec: RecordLine,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        let tokens = rec.tokens
        switch rec.b2 {
            case 0x56:
                guard tokens.count >= 3, let idx = parseInt(bytes, tokens[2]), idx >= 0 else {
                    throw .parseError(line: rec.line, message: "malformed #EV record")
                }
                try state.setExpr(rec.id, try state.env.appendParsedExpr(.bvar(idx), budget: &budget), line: rec.line)
            case 0x53:
                guard tokens.count >= 3, let lvl = parseInt(bytes, tokens[2]).flatMap({ state.level($0) }) else {
                    throw .parseError(line: rec.line, message: "malformed #ES record")
                }
                try state.setExpr(
                    rec.id,
                    try state.env.appendParsedExpr(.sort(level: lvl), budget: &budget),
                    line: rec.line
                )
            case 0x43:
                guard tokens.count >= 3, let nameIdx = parseInt(bytes, tokens[2]), let name = state.name(nameIdx) else {
                    throw .parseError(line: rec.line, message: "malformed #EC record")
                }
                var lvls: [Int] = []
                lvls.reserveCapacity(tokens.count - 3)
                for k in 3 ..< tokens.count {
                    guard let mapped = parseInt(bytes, tokens[k]).flatMap({ state.level($0) }) else {
                        throw .parseError(line: rec.line, message: "unknown universe index in #EC")
                    }
                    lvls.append(mapped)
                }
                let eID = try state.env.appendParsedExpr(.const(name: name, levels: lvls), budget: &budget)
                try state.setExpr(rec.id, eID, line: rec.line)
            case 0x41:
                guard tokens.count >= 4,
                    let fn = parseInt(bytes, tokens[2]).flatMap({ state.expr($0) }),
                    let arg = parseInt(bytes, tokens[3]).flatMap({ state.expr($0) })
                else { throw .parseError(line: rec.line, message: "malformed #EA record") }
                let eID = try state.env.appendParsedExpr(.app(fn: fn, arg: arg), budget: &budget)
                try state.setExpr(rec.id, eID, line: rec.line)
            case 0x4C, 0x50:
                guard tokens.count >= 6,
                    let binder = parseBinder(bytes, tokens[2]),
                    let nameIdx = parseInt(bytes, tokens[3]), let binderName = state.name(nameIdx),
                    let domain = parseInt(bytes, tokens[4]).flatMap({ state.expr($0) }),
                    let body = parseInt(bytes, tokens[5]).flatMap({ state.expr($0) })
                else { throw .parseError(line: rec.line, message: "malformed #EL/#EP record") }
                let expr: LeanExpr =
                    rec.b2 == 0x4C
                    ? .lam(name: binderName, domain: domain, body: body, info: binder)
                    : .forallE(name: binderName, domain: domain, body: body, info: binder)
                try state.setExpr(rec.id, try state.env.appendParsedExpr(expr, budget: &budget), line: rec.line)
            case 0x5A:
                guard tokens.count >= 6,
                    let nameIdx = parseInt(bytes, tokens[2]), let binderName = state.name(nameIdx),
                    let type = parseInt(bytes, tokens[3]).flatMap({ state.expr($0) }),
                    let value = parseInt(bytes, tokens[4]).flatMap({ state.expr($0) }),
                    let body = parseInt(bytes, tokens[5]).flatMap({ state.expr($0) })
                else { throw .parseError(line: rec.line, message: "malformed #EZ record") }
                let e: LeanExpr = .letE(name: binderName, type: type, value: value, body: body)
                try state.setExpr(rec.id, try state.env.appendParsedExpr(e, budget: &budget), line: rec.line)
            case 0x4A:
                guard tokens.count >= 5,
                    let typeIdx = parseInt(bytes, tokens[2]), let typeName = state.name(typeIdx),
                    let fieldIdx = parseInt(bytes, tokens[3]), fieldIdx >= 0,
                    let structExpr = parseInt(bytes, tokens[4]).flatMap({ state.expr($0) })
                else { throw .parseError(line: rec.line, message: "malformed #EJ record") }
                let e: LeanExpr = .proj(typeName: typeName, index: fieldIdx, structExpr: structExpr)
                try state.setExpr(rec.id, try state.env.appendParsedExpr(e, budget: &budget), line: rec.line)
            default:
                throw .parseError(line: rec.line, message: "unknown expression tag")
        }
    }

    static func parseDeclarationRecord(
        _ bytes: [UInt8],
        tokens: [TokenSlice],
        line: Int,
        state: inout ParseState
    ) throws(LeanError) {
        let tag = tokens[0]
        let len = tag.end - tag.start
        if len == 3 && bytes[tag.start + 1] == 0x41 && bytes[tag.start + 2] == 0x58 {
            guard tokens.count >= 3,
                let nameIdx = parseInt(bytes, tokens[1]), let name = state.name(nameIdx),
                let type = parseInt(bytes, tokens[2]).flatMap({ state.expr($0) })
            else { throw .parseError(line: line, message: "malformed #AX record") }
            try state.env.add(
                .axiom(
                    name: name,
                    levelParams: try parseNameList(bytes, tokens, from: 3, line: line, state: state),
                    type: type
                )
            )
            return
        }
        let isDef =
            len == 4 && bytes[tag.start + 1] == 0x44 && bytes[tag.start + 2] == 0x45 && bytes[tag.start + 3] == 0x46
        let isThm =
            len == 4 && bytes[tag.start + 1] == 0x54 && bytes[tag.start + 2] == 0x48 && bytes[tag.start + 3] == 0x4D
        if isDef || isThm {
            guard tokens.count >= 4,
                let nameIdx = parseInt(bytes, tokens[1]), let name = state.name(nameIdx),
                let type = parseInt(bytes, tokens[2]).flatMap({ state.expr($0) }),
                let value = parseInt(bytes, tokens[3]).flatMap({ state.expr($0) })
            else { throw .parseError(line: line, message: "malformed #DEF/#THM record") }
            var paramStart = 4
            if isDef && tokens.count >= 5 && tokens[4].end - tokens[4].start == 1 {
                let hint = bytes[tokens[4].start]
                if hint == 0x4F || hint == 0x52 || hint == 0x41 { paramStart = 5 }
            }
            let params = try parseNameList(bytes, tokens, from: paramStart, line: line, state: state)
            if isDef {
                try state.env.add(.definition(name: name, levelParams: params, type: type, value: value))
            } else {
                try state.env.add(.theorem(name: name, levelParams: params, type: type, value: value))
            }
            return
        }
        if len == 5 && bytes[tag.start + 1] == 0x51 { return }
        throw .parseError(line: line, message: "unknown declaration tag")
    }

    private static func parseNameList(
        _ bytes: [UInt8],
        _ tokens: [TokenSlice],
        from start: Int,
        line: Int,
        state: ParseState
    ) throws(LeanError) -> [String] {
        var out: [String] = []
        if start >= tokens.count { return out }
        out.reserveCapacity(tokens.count - start)
        for k in start ..< tokens.count {
            guard let idx = parseInt(bytes, tokens[k]), let name = state.name(idx) else {
                throw .parseError(line: line, message: "unknown name index")
            }
            out.append(name)
        }
        return out
    }
}
