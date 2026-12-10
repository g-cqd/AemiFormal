public import FormalSupport

/// Iterative parser for Lean 4's standard `lean4export` text format (ADR-0008 / Roadmap 0020).
public enum LeanExportParser {
    private struct State {
        var env = LeanEnvironment()
        var names: [Int: String] = [0: ""]
        var levelMap: [Int: Int] = [0: 0]
        var exprMap: [Int: Int] = [:]
    }

    public static func parse(_ text: String, budget: inout Budget) throws(LeanError) -> LeanEnvironment {
        do { try budget.checkBytes(text.utf8.count, operation: "LeanExportParser.parse") } catch { throw .limit(error) }
        var state = State()
        let lines = text.split(separator: "\n", omittingEmptySubsequences: false)
        for (idx, rawLine) in lines.enumerated() {
            let lineNo = idx + 1
            do { try budget.consumeSteps(operation: "LeanExportParser.parse") } catch { throw .limit(error) }
            let tokens = rawLine.split(whereSeparator: { $0 == " " || $0 == "\t" || $0 == "\r" }).map(String.init)
            guard !tokens.isEmpty else { continue }
            if tokens[0].hasPrefix("--") || tokens[0].hasPrefix(";") { continue }
            if lineNo == 1, tokens.count == 1, tokens[0].contains(".") { continue }

            if tokens[0].hasPrefix("#") {
                try parseDeclarationRecord(tokens, line: lineNo, state: &state)
            } else if tokens.count >= 2, let id = Int(tokens[0]) {
                try parseIndexedRecord(id: id, tokens: tokens, line: lineNo, state: &state, budget: &budget)
            } else {
                throw .parseError(line: lineNo, message: "unrecognized record `\(rawLine)`")
            }
        }
        return state.env
    }

    private static func parseIndexedRecord(
        id: Int,
        tokens: [String],
        line: Int,
        state: inout State,
        budget: inout Budget
    ) throws(LeanError) {
        let tag = tokens[1]
        switch tag {
            case "#NS", "#NI":
                guard tokens.count >= 4, let parent = Int(tokens[2]), let parentName = state.names[parent] else {
                    throw .parseError(line: line, message: "malformed \(tag) record")
                }
                state.names[id] = parentName.isEmpty ? tokens[3] : "\(parentName).\(tokens[3])"
            case "#US":
                guard tokens.count >= 3, let inner = Int(tokens[2]).flatMap({ state.levelMap[$0] }) else {
                    throw .parseError(line: line, message: "malformed #US record")
                }
                state.levelMap[id] = try state.env.internLevel(.succ(inner), budget: &budget)
            case "#UM", "#UIM":
                guard tokens.count >= 4,
                    let a = Int(tokens[2]).flatMap({ state.levelMap[$0] }),
                    let b = Int(tokens[3]).flatMap({ state.levelMap[$0] })
                else { throw .parseError(line: line, message: "malformed \(tag) record") }
                let level: LeanLevel = tag == "#UM" ? .max(a, b) : .imax(a, b)
                state.levelMap[id] = try state.env.internLevel(level, budget: &budget)
            case "#UP":
                guard tokens.count >= 3, let nameIdx = Int(tokens[2]), let paramName = state.names[nameIdx] else {
                    throw .parseError(line: line, message: "malformed #UP record")
                }
                state.levelMap[id] = try state.env.internLevel(.param(paramName), budget: &budget)
            default:
                try parseExprRecord(id: id, tokens: tokens, line: line, state: &state, budget: &budget)
        }
    }

    private static func parseExprRecord(
        id: Int,
        tokens: [String],
        line: Int,
        state: inout State,
        budget: inout Budget
    ) throws(LeanError) {
        let tag = tokens[1]
        switch tag {
            case "#EV":
                guard tokens.count >= 3, let idx = Int(tokens[2]), idx >= 0 else {
                    throw .parseError(line: line, message: "malformed #EV record")
                }
                state.exprMap[id] = try state.env.internExpr(.bvar(idx), budget: &budget)
            case "#ES":
                guard tokens.count >= 3, let lvl = Int(tokens[2]).flatMap({ state.levelMap[$0] }) else {
                    throw .parseError(line: line, message: "malformed #ES record")
                }
                state.exprMap[id] = try state.env.internExpr(.sort(level: lvl), budget: &budget)
            case "#EC":
                guard tokens.count >= 3, let nameIdx = Int(tokens[2]), let name = state.names[nameIdx] else {
                    throw .parseError(line: line, message: "malformed #EC record")
                }
                var lvls: [Int] = []
                for raw in tokens.dropFirst(3) {
                    guard let mapped = Int(raw).flatMap({ state.levelMap[$0] }) else {
                        throw .parseError(line: line, message: "unknown universe index `\(raw)` in #EC")
                    }
                    lvls.append(mapped)
                }
                state.exprMap[id] = try state.env.internExpr(.const(name: name, levels: lvls), budget: &budget)
            case "#EA":
                guard tokens.count >= 4,
                    let fn = Int(tokens[2]).flatMap({ state.exprMap[$0] }),
                    let arg = Int(tokens[3]).flatMap({ state.exprMap[$0] })
                else { throw .parseError(line: line, message: "malformed #EA record") }
                state.exprMap[id] = try state.env.internExpr(.app(fn: fn, arg: arg), budget: &budget)
            case "#EL", "#EP":
                guard tokens.count >= 6,
                    let binder = parseBinder(tokens[2]),
                    let nameIdx = Int(tokens[3]), let binderName = state.names[nameIdx],
                    let domain = Int(tokens[4]).flatMap({ state.exprMap[$0] }),
                    let body = Int(tokens[5]).flatMap({ state.exprMap[$0] })
                else { throw .parseError(line: line, message: "malformed \(tag) record") }
                let expr: LeanExpr =
                    tag == "#EL"
                    ? .lam(name: binderName, domain: domain, body: body, info: binder)
                    : .forallE(name: binderName, domain: domain, body: body, info: binder)
                state.exprMap[id] = try state.env.internExpr(expr, budget: &budget)
            case "#EZ":
                guard tokens.count >= 6,
                    let nameIdx = Int(tokens[2]), let binderName = state.names[nameIdx],
                    let type = Int(tokens[3]).flatMap({ state.exprMap[$0] }),
                    let value = Int(tokens[4]).flatMap({ state.exprMap[$0] }),
                    let body = Int(tokens[5]).flatMap({ state.exprMap[$0] })
                else { throw .parseError(line: line, message: "malformed #EZ record") }
                state.exprMap[id] = try state.env.internExpr(
                    .letE(name: binderName, type: type, value: value, body: body),
                    budget: &budget
                )
            case "#EJ":
                guard tokens.count >= 5,
                    let typeNameIdx = Int(tokens[2]), let typeName = state.names[typeNameIdx],
                    let fieldIdx = Int(tokens[3]), fieldIdx >= 0,
                    let structExpr = Int(tokens[4]).flatMap({ state.exprMap[$0] })
                else { throw .parseError(line: line, message: "malformed #EJ record") }
                state.exprMap[id] = try state.env.internExpr(
                    .proj(typeName: typeName, index: fieldIdx, structExpr: structExpr),
                    budget: &budget
                )
            default:
                throw .parseError(line: line, message: "unknown export tag `\(tag)`")
        }
    }

    private static func parseDeclarationRecord(
        _ tokens: [String],
        line: Int,
        state: inout State
    ) throws(LeanError) {
        switch tokens[0] {
            case "#AX":
                guard tokens.count >= 3,
                    let nameIdx = Int(tokens[1]), let name = state.names[nameIdx],
                    let type = Int(tokens[2]).flatMap({ state.exprMap[$0] })
                else { throw .parseError(line: line, message: "malformed #AX record") }
                let params = try parseNameList(tokens.dropFirst(3), line: line, names: state.names)
                try state.env.add(.axiom(name: name, levelParams: params, type: type))
            case "#DEF", "#THM":
                guard tokens.count >= 4,
                    let nameIdx = Int(tokens[1]), let name = state.names[nameIdx],
                    let type = Int(tokens[2]).flatMap({ state.exprMap[$0] }),
                    let value = Int(tokens[3]).flatMap({ state.exprMap[$0] })
                else { throw .parseError(line: line, message: "malformed \(tokens[0]) record") }
                let tail =
                    tokens[0] == "#DEF" && tokens.count >= 5 && ["O", "R", "A"].contains(tokens[4])
                    ? tokens.dropFirst(5) : tokens.dropFirst(4)
                let params = try parseNameList(tail, line: line, names: state.names)
                if tokens[0] == "#DEF" {
                    try state.env.add(.definition(name: name, levelParams: params, type: type, value: value))
                } else {
                    try state.env.add(.theorem(name: name, levelParams: params, type: type, value: value))
                }
            case "#QUOT":
                break
            default:
                throw .parseError(line: line, message: "unknown declaration tag `\(tokens[0])`")
        }
    }

    private static func parseNameList(_ slice: ArraySlice<String>, line: Int, names: [Int: String]) throws(LeanError)
        -> [String]
    {
        var out: [String] = []
        for raw in slice {
            guard let idx = Int(raw), let name = names[idx] else {
                throw .parseError(line: line, message: "unknown name index `\(raw)`")
            }
            out.append(name)
        }
        return out
    }

    private static func parseBinder(_ raw: String) -> LeanExpr.BinderInfo? {
        switch raw {
            case "#BD": .default
            case "#BI": .implicit
            case "#BS": .strictImplicit
            case "#BC": .instImplicit
            default: nil
        }
    }
}
