internal import AemiJSONEngine
internal import FormalSupport

extension LeanExportParser {
    static func parseNDJSONName(
        key: String,
        value: JSON,
        id: Int,
        line: Int,
        state: inout ParseState
    ) throws(LeanError) {
        if key == "str", value.isObject {
            var pre = -1
            var part: String?
            value.forEachMember { k, v in
                if k == "pre" { pre = v.int ?? -1 } else if k == "str" { part = v.string }
            }
            guard let parent = state.name(pre), let part else {
                throw .parseError(line: line, message: "malformed NDJSON Name.str")
            }
            state.setName(id, parent.isEmpty ? part : "\(parent).\(part)")
            return
        }
        if key == "num", value.isObject {
            var pre = -1
            var num: Int?
            value.forEachMember { k, v in
                if k == "pre" { pre = v.int ?? -1 } else if k == "i" { num = v.int }
            }
            guard let parent = state.name(pre), let num else {
                throw .parseError(line: line, message: "malformed NDJSON Name.num")
            }
            state.setName(id, parent.isEmpty ? "\(num)" : "\(parent).\(num)")
            return
        }
        throw .parseError(line: line, message: "unknown NDJSON name record")
    }

    static func parseNDJSONLevel(
        key: String,
        value: JSON,
        id: Int,
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        switch key {
            case "succ":
                guard let innerIdx = value.int, let inner = state.level(innerIdx) else {
                    throw .parseError(line: line, message: "unknown level index in succ")
                }
                state.setLevel(id, try state.env.appendParsedLevel(.succ(inner), budget: &budget))
            case "param":
                guard let nameIdx = value.int, let name = state.name(nameIdx) else {
                    throw .parseError(line: line, message: "unknown name index in level param")
                }
                state.setLevel(id, try state.env.appendParsedLevel(.param(name), budget: &budget))
            case "max", "imax":
                guard value.isArray, value.count == 2,
                    let a = value[index: 0].int.flatMap({ state.level($0) }),
                    let b = value[index: 1].int.flatMap({ state.level($0) })
                else { throw .parseError(line: line, message: "malformed NDJSON Level.\(key)") }
                state.setLevel(
                    id,
                    try state.env.appendParsedLevel(key == "max" ? .max(a, b) : .imax(a, b), budget: &budget)
                )
            default:
                throw .parseError(line: line, message: "unknown NDJSON level record")
        }
    }
}
