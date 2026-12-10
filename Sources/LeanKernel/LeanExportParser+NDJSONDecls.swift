internal import AemiJSONEngine
internal import FormalSupport

extension LeanExportParser {
    static func parseNDJSONDecl(
        _ root: JSON,
        line: Int,
        state: inout ParseState
    ) throws(LeanError) {
        let axNode = root["axiom"]
        if axNode.exists {
            for obj in try declEntries(axNode, line: line) {
                guard let nameIdx = obj["name"].int, let name = state.name(nameIdx),
                    let type = obj["type"].int.flatMap({ state.expr($0) })
                else { throw .parseError(line: line, message: "malformed NDJSON axiom") }
                let params = try parseNDJSONNames(obj["levelParams"], line: line, state: state)
                try state.env.add(.axiom(name: name, levelParams: params, type: type))
            }
            return
        }
        let defNode = root["def"]
        if defNode.exists {
            try parseValueDeclNode(defNode, kind: .def, line: line, state: &state)
            return
        }
        let opqNode = root["opaque"]
        if opqNode.exists {
            try parseValueDeclNode(opqNode, kind: .opaque, line: line, state: &state)
            return
        }
        let thmNode = root["thm"]
        if thmNode.exists {
            try parseValueDeclNode(thmNode, kind: .thm, line: line, state: &state)
            return
        }
        let quotNode = root["quot"]
        if quotNode.exists {
            for obj in try declEntries(quotNode, line: line) {
                guard let nameIdx = obj["name"].int, let name = state.name(nameIdx),
                    let type = obj["type"].int.flatMap({ state.expr($0) })
                else { throw .parseError(line: line, message: "malformed NDJSON quot") }
                let params = try parseNDJSONNames(obj["levelParams"], line: line, state: state)
                try state.env.add(.quotient(name: name, levelParams: params, type: type))
            }
            return
        }
        let indNode = root["inductive"]
        if indNode.isObject {
            try parseNDJSONInductive(indNode, line: line, state: &state)
            return
        }
        throw .parseError(line: line, message: "unknown NDJSON declaration record")
    }

    private enum ValueDeclKind { case def, opaque, thm }

    private static func parseValueDeclNode(
        _ node: JSON,
        kind: ValueDeclKind,
        line: Int,
        state: inout ParseState
    ) throws(LeanError) {
        for obj in try declEntries(node, line: line) {
            guard let nameIdx = obj["name"].int, let name = state.name(nameIdx),
                let type = obj["type"].int.flatMap({ state.expr($0) }),
                let value = obj["value"].int.flatMap({ state.expr($0) })
            else { throw .parseError(line: line, message: "malformed NDJSON def/opaque/thm") }
            let params = try parseNDJSONNames(obj["levelParams"], line: line, state: state)
            switch kind {
                case .def: try state.env.add(.definition(name: name, levelParams: params, type: type, value: value))
                case .opaque: try state.env.add(.opaque(name: name, levelParams: params, type: type, value: value))
                case .thm: try state.env.add(.theorem(name: name, levelParams: params, type: type, value: value))
            }
        }
    }

    private static func parseNDJSONInductive(
        _ ind: JSON,
        line: Int,
        state: inout ParseState
    ) throws(LeanError) {
        let typesNode = ind["types"].isArray ? ind["types"] : ind["inductiveVals"]
        let ctorsNode = ind["ctors"].isArray ? ind["ctors"] : ind["constructorVals"]
        let recsNode = ind["recs"].isArray ? ind["recs"] : ind["recursorVals"]

        for obj in typesNode.array ?? [] {
            guard let nameIdx = obj["name"].int, let name = state.name(nameIdx),
                let type = obj["type"].int.flatMap({ state.expr($0) }),
                let numParams = obj["numParams"].int,
                let numIndices = obj["numIndices"].int
            else { throw .parseError(line: line, message: "malformed NDJSON InductiveVal") }
            let params = try parseNDJSONNames(obj["levelParams"], line: line, state: state)
            let ctors = try parseNDJSONNames(obj["ctors"], line: line, state: state)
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
        }
        for obj in recsNode.array ?? [] {
            try parseNDJSONRecursor(obj, line: line, state: &state)
        }
    }

    private static func parseNDJSONRecursor(
        _ obj: JSON,
        line: Int,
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
        var rules: [String: Int] = [:]
        for ruleObj in obj["rules"].array ?? [] {
            guard let ctorIdx = ruleObj["ctor"].int, let ctorName = state.name(ctorIdx),
                let rhs = ruleObj["rhs"].int.flatMap({ state.expr($0) })
            else { throw .parseError(line: line, message: "malformed NDJSON RecursorRule") }
            rules[ctorName] = rhs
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
                    rules: rules
                )
            )
        )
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
