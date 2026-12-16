internal import AemiJSONEngine
internal import FormalSupport

extension LeanExportParser {
    enum NDJSONPayloadKind: UInt8 {
        case unknown
        case str, num
        case succ, param, max, imax
        case bvar, sort, const, app, lam, forallE, letE, proj, natVal, strVal, mdata
        case axiom, def, opaque, thm, quot, inductive
    }

    @inline(__always)
    static func keyEquals(_ key: Span<UInt8>, _ literal: StaticString) -> Bool {
        guard key.count == literal.utf8CodeUnitCount else { return false }
        // SAFETY: `literal` is a compile-time constant UTF-8 buffer; `key.count == litSpan.count` checked above.
        return literal.withUTF8Buffer { lit in
            let litSpan = unsafe lit.span
            for i in 0 ..< litSpan.count where key[i] != litSpan[i] { return false }
            return true
        }
    }

    @inline(__always)
    static func classifyPayloadKey(_ key: Span<UInt8>) -> NDJSONPayloadKind {
        switch key.count {
            case 3: return classifyKey3(key)
            case 4: return classifyKey4(key)
            case 5: return classifyKey5(key)
            case 6:
                if keyEquals(key, "natVal") { return .natVal }
                if keyEquals(key, "strVal") { return .strVal }
                if keyEquals(key, "opaque") { return .opaque }
            case 7:
                if keyEquals(key, "forallE") { return .forallE }
            case 9:
                if keyEquals(key, "inductive") { return .inductive }
            default:
                break
        }
        return .unknown
    }

    @inline(__always)
    private static func classifyKey3(_ key: Span<UInt8>) -> NDJSONPayloadKind {
        if keyEquals(key, "app") { return .app }
        if keyEquals(key, "lam") { return .lam }
        if keyEquals(key, "def") { return .def }
        if keyEquals(key, "thm") { return .thm }
        if keyEquals(key, "str") { return .str }
        if keyEquals(key, "num") { return .num }
        if keyEquals(key, "max") { return .max }
        return .unknown
    }

    @inline(__always)
    private static func classifyKey4(_ key: Span<UInt8>) -> NDJSONPayloadKind {
        if keyEquals(key, "bvar") { return .bvar }
        if keyEquals(key, "sort") { return .sort }
        if keyEquals(key, "letE") { return .letE }
        if keyEquals(key, "proj") { return .proj }
        if keyEquals(key, "succ") { return .succ }
        if keyEquals(key, "imax") { return .imax }
        if keyEquals(key, "quot") { return .quot }
        return .unknown
    }

    @inline(__always)
    private static func classifyKey5(_ key: Span<UInt8>) -> NDJSONPayloadKind {
        if keyEquals(key, "const") { return .const }
        if keyEquals(key, "param") { return .param }
        if keyEquals(key, "mdata") { return .mdata }
        if keyEquals(key, "axiom") { return .axiom }
        return .unknown
    }

    static func parseNDJSONName(
        kind: NDJSONPayloadKind,
        value: JSON,
        id: Int,
        line: Int,
        state: inout ParseState
    ) throws(LeanError) {
        if kind == .str, value.isObject {
            var pre = -1
            var part: String?
            value.forEachMemberUTF8 { k, v in
                if keyEquals(k, "pre") { pre = v.int ?? -1 } else if keyEquals(k, "str") { part = v.string }
            }
            guard let parent = state.name(pre), let part else {
                throw .parseError(line: line, message: "malformed NDJSON Name.str")
            }
            try state.setName(id, parent.isEmpty ? part : "\(parent).\(part)", line: line)
            return
        }
        if kind == .num, value.isObject {
            var pre = -1
            var num: Int?
            value.forEachMemberUTF8 { k, v in
                if keyEquals(k, "pre") { pre = v.int ?? -1 } else if keyEquals(k, "i") { num = v.int }
            }
            guard let parent = state.name(pre), let num else {
                throw .parseError(line: line, message: "malformed NDJSON Name.num")
            }
            try state.setName(id, parent.isEmpty ? "\(num)" : "\(parent).\(num)", line: line)
            return
        }
        throw .parseError(line: line, message: "unknown NDJSON name record")
    }

    static func parseNDJSONLevel(
        kind: NDJSONPayloadKind,
        value: JSON,
        id: Int,
        line: Int,
        state: inout ParseState,
        budget: inout Budget
    ) throws(LeanError) {
        switch kind {
            case .succ:
                guard let innerIdx = value.int, let inner = state.level(innerIdx) else {
                    throw .parseError(line: line, message: "unknown level index in succ")
                }
                try state.setLevel(id, try state.env.appendParsedLevel(.succ(inner), budget: &budget), line: line)
            case .param:
                guard let nameIdx = value.int, let name = state.name(nameIdx) else {
                    throw .parseError(line: line, message: "unknown name index in level param")
                }
                try state.setLevel(id, try state.env.appendParsedLevel(.param(name), budget: &budget), line: line)
            case .max, .imax:
                guard value.isArray, value.count == 2,
                    let a = value[index: 0].int.flatMap({ state.level($0) }),
                    let b = value[index: 1].int.flatMap({ state.level($0) })
                else { throw .parseError(line: line, message: "malformed NDJSON Level.max/imax") }
                try state.setLevel(
                    id,
                    try state.env.appendParsedLevel(kind == .max ? .max(a, b) : .imax(a, b), budget: &budget),
                    line: line
                )
            default:
                throw .parseError(line: line, message: "unknown NDJSON level record")
        }
    }
}
