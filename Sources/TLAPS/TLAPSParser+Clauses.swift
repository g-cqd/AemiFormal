extension TLAPSParser {
    static func parseTheoremHeader(_ raw: String) -> (name: String, body: String) {
        var rest = raw
        for kw in ["THEOREM ", "LEMMA ", "PROPOSITION ", "COROLLARY "] where rest.hasPrefix(kw) {
            rest = trim(String(rest.dropFirst(kw.count)))
            break
        }
        if let eqIdx = findSubstring("==", in: rest) {
            let name = trim(String(rest[..<eqIdx]))
            let after = trim(String(rest[rest.index(eqIdx, offsetBy: 2)...]))
            if !name.isEmpty, !name.contains(" ") {
                return (name, after)
            }
        }
        return ("UnnamedTheorem", rest)
    }

    static func parseStepPrefix(_ line: String) -> (level: Int, label: String, rest: String)? {
        guard line.hasPrefix("<") else { return nil }
        guard let closeIdx = line.firstIndex(of: ">") else { return nil }
        let levelStr = String(line[line.index(after: line.startIndex) ..< closeIdx])
        guard let level = Int(levelStr), level > 0 else { return nil }
        let afterClose = line[line.index(after: closeIdx)...]
        guard let dotIdx = afterClose.firstIndex(of: ".") else { return nil }
        let label = trim(String(afterClose[..<dotIdx]))
        guard !label.isEmpty, !label.contains(" ") else { return nil }
        let rest = trim(String(afterClose[afterClose.index(after: dotIdx)...]))
        return (level, label, rest)
    }

    static func splitInlineJustification(_ text: String) -> (core: String, just: TLAPSJustification?) {
        let t = trim(text)
        if let idx = findKeyword("PROOF ", in: t) {
            let core = trim(String(t[..<idx]))
            let tail = trim(String(t[t.index(idx, offsetBy: 6)...]))
            return (core, parseLeafJustification(tail))
        }
        if let idx = findKeyword("BY ", in: t) {
            let core = trim(String(t[..<idx]))
            let tail = trim(String(t[t.index(idx, offsetBy: 3)...]))
            return (core, parseByClause(tail))
        }
        if t.hasSuffix(" OBVIOUS") {
            return (trim(String(t.dropLast(8))), .obvious)
        }
        if t.hasSuffix(" OMITTED") {
            return (trim(String(t.dropLast(8))), .omitted)
        }
        if t == "OBVIOUS" { return ("", .obvious) }
        if t == "OMITTED" { return ("", .omitted) }
        return (t, nil)
    }

    static func parseLeafJustification(_ text: String) -> TLAPSJustification {
        let t = trim(text)
        if t == "OBVIOUS" { return .obvious }
        if t == "OMITTED" { return .omitted }
        if t.hasPrefix("BY ") { return parseByClause(String(t.dropFirst(3))) }
        return .structured
    }

    static func parseByClause(_ clause: String) -> TLAPSJustification {
        let trimmed = trim(clause)
        if let defIdx = findKeyword("DEF ", in: trimmed) {
            let factsPart = trim(String(trimmed[..<defIdx]))
            let defsPart = trim(String(trimmed[trimmed.index(defIdx, offsetBy: 4)...]))
            return .by(facts: splitCSV(factsPart), defs: splitCSV(defsPart))
        }
        if trimmed.hasPrefix("DEF ") {
            return .by(facts: [], defs: splitCSV(String(trimmed.dropFirst(4))))
        }
        return .by(facts: splitCSV(trimmed), defs: [])
    }

    static func splitAssumeProve(_ text: String) -> (assumptions: [String], goal: String) {
        let t = trim(text)
        guard t.hasPrefix("ASSUME "), let proveIdx = findKeyword("PROVE ", in: t) else {
            return ([], t)
        }
        let assumeBody = trim(String(t[t.index(t.startIndex, offsetBy: 7) ..< proveIdx]))
        let goal = trim(String(t[t.index(proveIdx, offsetBy: 6)...]))
        let assumptions = splitTopLevelCommas(assumeBody)
        return (assumptions, goal)
    }

    private static func splitCSV(_ s: String) -> [String] {
        s.split(separator: ",").map { trim(String($0)) }.filter { !$0.isEmpty }
    }

    private static func splitTopLevelCommas(_ s: String) -> [String] {
        var parts: [String] = []
        var current = ""
        var depth = 0
        for ch in s {
            if ch == "(" || ch == "[" || ch == "{" { depth += 1 }
            if ch == ")" || ch == "]" || ch == "}" { depth = max(0, depth - 1) }
            if ch == "," && depth == 0 {
                let t = trim(current)
                if !t.isEmpty { parts.append(t) }
                current = ""
            } else {
                current.append(ch)
            }
        }
        let t = trim(current)
        if !t.isEmpty { parts.append(t) }
        return parts
    }

    static func findKeyword(_ kw: String, in text: String) -> String.Index? {
        if text.hasPrefix(kw) { return text.startIndex }
        let padded = " " + kw
        guard let idx = findSubstring(padded, in: text) else { return nil }
        return text.index(after: idx)
    }

    static func findSubstring(_ needle: String, in haystack: String) -> String.Index? {
        guard !needle.isEmpty, haystack.count >= needle.count else { return nil }
        var idx = haystack.startIndex
        while idx < haystack.endIndex {
            if haystack[idx...].hasPrefix(needle) { return idx }
            idx = haystack.index(after: idx)
        }
        return nil
    }
}
