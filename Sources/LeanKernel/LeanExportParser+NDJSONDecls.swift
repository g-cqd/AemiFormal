internal import AemiJSONEngine
internal import FormalSupport

extension LeanExportParser {
    static func parseNDJSONDecl(
        kind: NDJSONPayloadKind,
        value: JSON,
        line: Int,
        state: inout ParseState
    ) throws(LeanError) {
        switch kind {
            case .axiom:
                for obj in try declEntries(value, line: line) {
                    guard let nameIdx = obj["name"].int, let name = state.name(nameIdx),
                        let type = obj["type"].int.flatMap({ state.expr($0) })
                    else { throw .parseError(line: line, message: "malformed NDJSON axiom") }
                    let params = try parseNDJSONNames(obj["levelParams"], line: line, state: state)
                    try state.env.add(.axiom(name: name, levelParams: params, type: type))
                    if obj["isUnsafe"].bool == true { state.env.markUnsafe(name) }
                }
            case .def:
                try parseValueDeclNode(value, kind: .def, line: line, state: &state)
            case .opaque:
                try parseValueDeclNode(value, kind: .opaque, line: line, state: &state)
            case .thm:
                try parseValueDeclNode(value, kind: .thm, line: line, state: &state)
            case .quot:
                for obj in try declEntries(value, line: line) {
                    guard let nameIdx = obj["name"].int, let name = state.name(nameIdx),
                        let type = obj["type"].int.flatMap({ state.expr($0) })
                    else { throw .parseError(line: line, message: "malformed NDJSON quot") }
                    let params = try parseNDJSONNames(obj["levelParams"], line: line, state: state)
                    try state.env.add(.quotient(name: name, levelParams: params, type: type))
                }
            case .inductive:
                guard value.isObject else { throw .parseError(line: line, message: "malformed NDJSON inductive") }
                try parseNDJSONInductive(value, line: line, state: &state)
            default:
                throw .parseError(line: line, message: "unknown NDJSON declaration record")
        }
    }

    private enum ValueDeclKind { case def, opaque, thm }

    private static func parseValueDeclNode(
        _ node: JSON,
        kind: ValueDeclKind,
        line: Int,
        state: inout ParseState
    ) throws(LeanError) {
        for obj in try declEntries(node, line: line) {
            var nameIdx = -1
            var typeIdx = -1
            var valueIdx = -1
            var paramsNode: JSON?
            var hintsNode: JSON?
            var isUnsafeOrPartial = false
            obj.forEachMemberUTF8 { k, v in
                if keyEquals(k, "name") {
                    nameIdx = v.int ?? -1
                } else if keyEquals(k, "type") {
                    typeIdx = v.int ?? -1
                } else if keyEquals(k, "value") {
                    valueIdx = v.int ?? -1
                } else if keyEquals(k, "levelParams") {
                    paramsNode = v
                } else if keyEquals(k, "hints") {
                    hintsNode = v
                } else if keyEquals(k, "safety") {
                    if !v.utf8Equals("safe") { isUnsafeOrPartial = true }
                } else if keyEquals(k, "isUnsafe") {
                    if v.bool == true { isUnsafeOrPartial = true }
                }
            }
            guard let name = state.name(nameIdx), let type = state.expr(typeIdx), let value = state.expr(valueIdx)
            else { throw .parseError(line: line, message: "malformed NDJSON def/opaque/thm") }
            let params: [String] =
                if let paramsNode { try parseNDJSONNames(paramsNode, line: line, state: state) } else { [] }
            switch kind {
                case .def:
                    try state.env.add(.definition(name: name, levelParams: params, type: type, value: value))
                    if let hintsNode { state.env.definitionHeights[name] = parseNDJSONHints(hintsNode) }
                case .opaque: try state.env.add(.opaque(name: name, levelParams: params, type: type, value: value))
                case .thm: try state.env.add(.theorem(name: name, levelParams: params, type: type, value: value))
            }
            if isUnsafeOrPartial { state.env.markUnsafe(name) }
        }
    }

    private static func parseNDJSONHints(_ node: JSON) -> Int32 {
        if node.utf8Equals("opaque") { return 0 }
        if node.utf8Equals("abbrev") { return Int32.max }
        if node.isObject, let reg = node["regular"].int { return Int32(clamping: max(1, reg)) }
        return 1
    }

    private static func parseNDJSONInductive(
        _ ind: JSON,
        line: Int,
        state: inout ParseState
    ) throws(LeanError) {
        let typesNode = ind["types"].isArray ? ind["types"] : ind["inductiveVals"]
        let ctorsNode = ind["ctors"].isArray ? ind["ctors"] : ind["constructorVals"]
        let recsNode = ind["recs"].isArray ? ind["recs"] : ind["recursorVals"]

        let blockID = state.env.nextInductiveBlockID
        state.env.nextInductiveBlockID += 1
        var blockTypeNames: Set<LeanExactName> = []
        for obj in typesNode.array ?? [] {
            if let nameIdx = obj["name"].int, let name = state.name(nameIdx) {
                blockTypeNames.insert(LeanExactName(name))
            }
        }
        for obj in typesNode.array ?? [] {
            guard let nameIdx = obj["name"].int, let name = state.name(nameIdx),
                let type = obj["type"].int.flatMap({ state.expr($0) }),
                let numParams = obj["numParams"].int,
                let numIndices = obj["numIndices"].int
            else { throw .parseError(line: line, message: "malformed NDJSON InductiveVal") }
            let params = try parseNDJSONNames(obj["levelParams"], line: line, state: state)
            let ctors = try parseNDJSONNames(obj["ctors"], line: line, state: state)
            let allNames = try parseNDJSONNames(obj["all"], line: line, state: state)
            try state.env.add(
                .inductive(
                    .init(
                        name: name,
                        levelParams: params,
                        type: type,
                        numParams: numParams,
                        numIndices: numIndices,
                        constructors: ctors
                    )
                )
            )
            state.env.registerInductiveBlock(
                name: name,
                blockID: blockID,
                mutuals: blockTypeNames.union(allNames.map(LeanExactName.init)).union([LeanExactName(name)])
            )
            if obj["isUnsafe"].bool == true { state.env.markUnsafe(name) }
        }
        for obj in ctorsNode.array ?? [] {
            guard let nameIdx = obj["name"].int, let name = state.name(nameIdx),
                let inductIdx = obj["induct"].int, let inductName = state.name(inductIdx),
                let type = obj["type"].int.flatMap({ state.expr($0) }),
                let numParams = obj["numParams"].int,
                let numFields = obj["numFields"].int,
                let cidx = obj["cidx"].int
            else { throw .parseError(line: line, message: "malformed NDJSON ConstructorVal") }
            let params = try parseNDJSONNames(obj["levelParams"], line: line, state: state)
            try state.env.add(
                .constructor(
                    .init(
                        name: name,
                        inductiveName: inductName,
                        levelParams: params,
                        type: type,
                        numParams: numParams,
                        numFields: numFields,
                        ctorIndex: cidx
                    )
                )
            )
            state.env.registerInductiveBlock(name: name, blockID: blockID)
            if obj["isUnsafe"].bool == true { state.env.markUnsafe(name) }
        }
        for obj in recsNode.array ?? [] {
            try parseNDJSONRecursor(obj, line: line, blockID: blockID, state: &state)
        }
    }

    private static func parseNDJSONRecursor(
        _ obj: JSON,
        line: Int,
        blockID: Int,
        state: inout ParseState
    ) throws(LeanError) {
        guard let nameIdx = obj["name"].int, let name = state.name(nameIdx),
            let type = obj["type"].int.flatMap({ state.expr($0) }),
            let numParams = obj["numParams"].int,
            let numMotives = obj["numMotives"].int,
            let numMinors = obj["numMinors"].int,
            let numIndices = obj["numIndices"].int
        else { throw .parseError(line: line, message: "malformed NDJSON RecursorVal") }
        let params = try parseNDJSONNames(obj["levelParams"], line: line, state: state)
        let allNames = try parseNDJSONNames(obj["all"], line: line, state: state)
        var rules: [(ctor: String, rhs: Int)] = []
        for ruleObj in obj["rules"].array ?? [] {
            guard let ctorIdx = ruleObj["ctor"].int, let ctorName = state.name(ctorIdx),
                let rhs = ruleObj["rhs"].int.flatMap({ state.expr($0) })
            else { throw .parseError(line: line, message: "malformed NDJSON RecursorRule") }
            if rules.contains(where: { leanExactStringEquals($0.ctor, ctorName) }) {
                throw .parseError(line: line, message: "duplicate recursor rule for constructor `\(ctorName)`")
            }
            rules.append((ctorName, rhs))
        }
        try state.env.add(
            .recursor(
                .init(
                    name: name,
                    inductiveName: allNames.first ?? name,
                    levelParams: params,
                    type: type,
                    numParams: numParams,
                    numMotives: numMotives,
                    numMinors: numMinors,
                    numIndices: numIndices,
                    isK: obj["k"].bool ?? false,
                    ruleList: rules
                )
            )
        )
        state.env.registerInductiveBlock(name: name, blockID: blockID)
        if obj["isUnsafe"].bool == true { state.env.markUnsafe(name) }
    }

    static func parseNDJSONNames(_ node: JSON, line: Int, state: ParseState) throws(LeanError) -> [String] {
        guard let elements = node.array else { return [] }
        var out: [String] = []
        out.reserveCapacity(elements.count)
        for elem in elements {
            guard let idx = elem.int, let name = state.name(idx) else {
                throw .parseError(line: line, message: "unknown name index in NDJSON array")
            }
            out.append(name)
        }
        return out
    }

    static func parseNDJSONLevels(_ node: JSON, line: Int, state: ParseState) throws(LeanError) -> [Int] {
        guard let elements = node.array else { return [] }
        var out: [Int] = []
        out.reserveCapacity(elements.count)
        for elem in elements {
            guard let idx = elem.int, let lvl = state.level(idx) else {
                throw .parseError(line: line, message: "unknown level index in NDJSON array")
            }
            out.append(lvl)
        }
        return out
    }

    private static func declEntries(_ node: JSON, line: Int) throws(LeanError) -> [JSON] {
        if node.isObject { return [node] }
        if let arr = node.array { return arr }
        throw .parseError(line: line, message: "expected object or array for NDJSON declaration")
    }
}
