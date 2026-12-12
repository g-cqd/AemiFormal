public import FormalSupport

/// Iterative parser extracting TLA+ `THEOREM`/`LEMMA` declarations and structured `PROOF`
/// hierarchies (`<n>label.`, `ASSUME`/`PROVE`, `SUFFICES`, `BY DEF`, `OBVIOUS`, `OMITTED`, `QED`).
public enum TLAPSParser {
    public struct ParsedDocument: Equatable, Sendable {
        /// TLA+ source with `THEOREM`/`LEMMA`/`PROOF` sections stripped for ``TLAParser``.
        public let baseModuleSource: String
        public let theorems: [TLAPSTheorem]
    }

    private static let theoremHeaders = ["THEOREM ", "LEMMA ", "PROPOSITION ", "COROLLARY "]

    public static func parse(_ source: String, budget: inout Budget) throws(TLAPSError) -> ParsedDocument {
        let lines = source.split(separator: "\n", omittingEmptySubsequences: false).map(String.init)
        var baseLines: [String] = []
        var theorems: [TLAPSTheorem] = []
        var idx = 0

        while idx < lines.count {
            do { try budget.consumeSteps(operation: "tlaps.parse") } catch { throw .limitExceeded(error) }
            let trimmed = trim(lines[idx])
            if startsWithAny(trimmed, prefixes: theoremHeaders) {
                let (thm, nextIdx) = try parseTheorem(lines: lines, startIndex: idx, budget: &budget)
                theorems.append(thm)
                idx = nextIdx
                continue
            }
            baseLines.append(lines[idx])
            idx += 1
        }
        return ParsedDocument(baseModuleSource: baseLines.joined(separator: "\n"), theorems: theorems)
    }

    private static func parseTheorem(
        lines: [String],
        startIndex: Int,
        budget: inout Budget
    ) throws(TLAPSError) -> (TLAPSTheorem, Int) {
        var idx = startIndex
        var headerLines: [String] = []
        while idx < lines.count {
            let t = trim(lines[idx])
            if idx > startIndex
                && (t == "PROOF" || t.hasPrefix("PROOF ") || t == "OBVIOUS" || t == "OMITTED"
                    || t.hasPrefix("BY ") || t.hasPrefix("====") || startsWithAny(t, prefixes: theoremHeaders))
            {
                break
            }
            headerLines.append(t)
            idx += 1
        }

        let headerJoined = headerLines.joined(separator: " ")
        let (name, bodyAfterHeader) = parseTheoremHeader(headerJoined)
        let (stmtPart, inlineJust) = splitInlineJustification(bodyAfterHeader)
        let (assumptions, goal) = splitAssumeProve(stmtPart)

        if let inlineJust {
            return (
                TLAPSTheorem(
                    name: name,
                    assumptions: assumptions,
                    goal: goal,
                    justification: inlineJust,
                    steps: []
                ),
                idx
            )
        }

        var justification: TLAPSJustification = .omitted
        var steps: [TLAPSProofStep] = []

        if idx < lines.count {
            let nextTrim = trim(lines[idx])
            if nextTrim == "OBVIOUS" {
                justification = .obvious
                idx += 1
            } else if nextTrim == "OMITTED" {
                justification = .omitted
                idx += 1
            } else if nextTrim.hasPrefix("BY ") {
                justification = parseByClause(String(nextTrim.dropFirst(3)))
                idx += 1
            } else if nextTrim == "PROOF" || nextTrim.hasPrefix("PROOF ") {
                let rest = trim(String(nextTrim.dropFirst(5)))
                idx += 1
                if !rest.isEmpty {
                    justification = parseLeafJustification(rest)
                } else {
                    justification = .structured
                    (steps, idx) = try parseProofSteps(lines: lines, startIndex: idx, budget: &budget)
                }
            }
        }
        return (
            TLAPSTheorem(
                name: name,
                assumptions: assumptions,
                goal: goal,
                justification: justification,
                steps: steps
            ),
            idx
        )
    }

    private static func parseProofSteps(
        lines: [String],
        startIndex: Int,
        budget: inout Budget
    ) throws(TLAPSError) -> ([TLAPSProofStep], Int) {
        var idx = startIndex
        var steps: [TLAPSProofStep] = []

        while idx < lines.count {
            do { try budget.consumeSteps(operation: "tlaps.parseStep") } catch { throw .limitExceeded(error) }
            let t = trim(lines[idx])
            if t.isEmpty || t.hasPrefix("\\*") {
                idx += 1
                continue
            }
            if t.hasPrefix("====") || startsWithAny(t, prefixes: theoremHeaders) { break }
            guard let (level, label, rest) = parseStepPrefix(t) else {
                if !steps.isEmpty {
                    let prev = steps.removeLast()
                    let merged = mergeContinuation(prev, line: t)
                    steps.append(merged)
                    idx += 1
                    continue
                }
                break
            }
            var rawBody = rest
            idx += 1
            while idx < lines.count {
                let peek = trim(lines[idx])
                if peek.isEmpty || peek.hasPrefix("\\*") || peek.hasPrefix("====")
                    || startsWithAny(peek, prefixes: theoremHeaders) || parseStepPrefix(peek) != nil
                {
                    break
                }
                rawBody += " " + peek
                idx += 1
            }
            steps.append(buildStep(level: level, label: label, body: trim(rawBody)))
        }
        return (steps, idx)
    }

    private static func buildStep(level: Int, label: String, body: String) -> TLAPSProofStep {
        let (core, just) = splitInlineJustification(body)
        let trimmedCore = trim(core)
        let finalJust = just ?? .structured

        if trimmedCore == "QED" || trimmedCore.hasPrefix("QED ") {
            return TLAPSProofStep(level: level, label: label, kind: .qed, justification: finalJust)
        }
        if trimmedCore.hasPrefix("SUFFICES ") {
            let after = trim(String(trimmedCore.dropFirst(9)))
            let (assumes, goal) = splitAssumeProve(after)
            return TLAPSProofStep(
                level: level,
                label: label,
                kind: .suffices(assumptions: assumes, goal: goal),
                justification: finalJust
            )
        }
        if trimmedCore.hasPrefix("ASSUME ") {
            let (assumes, goal) = splitAssumeProve(trimmedCore)
            return TLAPSProofStep(
                level: level,
                label: label,
                kind: .assumeProve(assumptions: assumes, goal: goal),
                justification: finalJust
            )
        }
        return TLAPSProofStep(
            level: level,
            label: label,
            kind: .claim(statement: trimmedCore),
            justification: finalJust
        )
    }

    private static func mergeContinuation(_ step: TLAPSProofStep, line: String) -> TLAPSProofStep {
        if step.justification == .structured {
            let just = parseLeafJustification(line)
            if just != .structured {
                return TLAPSProofStep(level: step.level, label: step.label, kind: step.kind, justification: just)
            }
        }
        return step
    }

    static func trim(_ s: String) -> String {
        var slice = s[...]
        while let first = slice.first, first == " " || first == "\t" || first == "\r" {
            slice = slice.dropFirst()
        }
        while let last = slice.last, last == " " || last == "\t" || last == "\r" {
            slice = slice.dropLast()
        }
        return String(slice)
    }

    private static func startsWithAny(_ s: String, prefixes: [String]) -> Bool {
        prefixes.contains { s.hasPrefix($0) }
    }
}
