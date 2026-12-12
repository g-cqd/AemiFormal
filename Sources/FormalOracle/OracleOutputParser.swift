internal import Foundation

/// Deterministic parsers for Java TLC 1.7.4 stdout/stderr, SANY XML, Z3 output, and `.buggy.cfg`
/// control detection (Roadmap 0043).
public enum OracleOutputParser {
    /// Recognizes a `.buggy.cfg` control configuration file (must fail model checking).
    public static func isBuggyControl(configPath: String) -> Bool {
        configPath.lowercased().hasSuffix(".buggy.cfg")
    }

    /// Parses Java TLC `stdout`/`stderr` into verdict, distinct states, generated states, and diameter.
    public static func parseJavaTLC(stdout: String, stderr: String, exitCode: Int32) -> OracleRunResult {
        let combined = stdout + "\n" + stderr
        let lines = combined.split(separator: "\n", omittingEmptySubsequences: false).map(String.init)

        var verdict: OracleVerdict = exitCode == 0 ? .ok : .unknown
        var distinctStates: Int?
        var generatedStates: Int?
        var diameter: Int?

        for line in lines {
            let trimmed = line.trimmingCharacters(in: .whitespaces)
            if trimmed.contains("Model checking completed. No error has been found.") {
                verdict = .ok
            } else if let inv = extractInvariantViolation(from: trimmed) {
                verdict = .invariantViolated(name: inv)
            } else if trimmed.contains("Deadlock reached.") {
                verdict = .deadlock
            } else if trimmed.contains("Temporal properties were violated.") {
                verdict = .livenessViolated(name: "TemporalProperty")
            } else if trimmed.contains("Parsing or semantic analysis failed") || trimmed.contains("Lexical error") {
                verdict = .parseError(trimmed)
            }
            if let counts = extractTLCCounts(from: trimmed) {
                generatedStates = counts.generated
                distinctStates = counts.distinct
            }
            if let depth = extractTLCDiameter(from: trimmed) {
                diameter = depth
            }
        }

        return OracleRunResult(
            tool: .javaTLC,
            verdict: verdict,
            distinctStates: distinctStates,
            transitionsChecked: generatedStates,
            diameter: diameter,
            exitCode: exitCode,
            stdout: stdout,
            stderr: stderr
        )
    }

    /// Parses SANY `XMLExporter -o` XML output into module name, operator count, located nodes, and max level.
    public static func parseSANXXML(_ xml: String) -> OracleSANYReport {
        var moduleName: String?
        if let modRange = xml.range(of: "<ModuleNode>"),
            let nameStart = xml.range(of: "<uniquename>", range: modRange.upperBound ..< xml.endIndex),
            let nameEnd = xml.range(of: "</uniquename>", range: nameStart.upperBound ..< xml.endIndex)
        {
            moduleName = String(xml[nameStart.upperBound ..< nameEnd.lowerBound])
        }
        let opCount =
            countOccurrences(of: "<UserDefinedOpKind>", in: xml)
            + countOccurrences(of: "<OpDefNode>", in: xml)
        let locCount = countOccurrences(of: "<location>", in: xml) + countOccurrences(of: "<location/>", in: xml)
        var maxLevel = 0
        var searchStart = xml.startIndex
        while let open = xml.range(of: "<level>", range: searchStart ..< xml.endIndex),
            let close = xml.range(of: "</level>", range: open.upperBound ..< xml.endIndex)
        {
            if let lvl = Int(xml[open.upperBound ..< close.lowerBound].trimmingCharacters(in: .whitespaces)),
                lvl > maxLevel
            {
                maxLevel = lvl
            }
            searchStart = close.upperBound
        }
        return OracleSANYReport(
            moduleName: moduleName,
            operatorCount: opCount,
            locatedNodeCount: locCount,
            maxLevel: maxLevel
        )
    }

    /// Parses Z3 / SMT-LIB 2 stdout lines into normalized `sat` / `unsat` / `unknown` verdict.
    public static func parseSMTOutput(_ stdout: String) -> OracleVerdict {
        var last: OracleVerdict = .unknown
        for rawLine in stdout.split(separator: "\n") {
            let line = rawLine.trimmingCharacters(in: .whitespacesAndNewlines)
            if line == "sat" { last = .sat }
            if line == "unsat" { last = .unsat }
            if line.hasPrefix("(error") { return .parseError(line) }
        }
        return last
    }

    private static func extractInvariantViolation(from line: String) -> String? {
        guard let start = line.range(of: "Invariant "),
            let end = line.range(of: " is violated.", range: start.upperBound ..< line.endIndex)
        else { return nil }
        return String(line[start.upperBound ..< end.lowerBound]).trimmingCharacters(in: .whitespaces)
    }

    private static func extractTLCCounts(from line: String) -> (generated: Int, distinct: Int)? {
        guard line.contains("states generated,"), line.contains("distinct states found") else { return nil }
        let parts = line.split(separator: " ")
        var ints: [Int] = []
        for token in parts {
            let cleaned = token.replacingOccurrences(of: ",", with: "")
            if let n = Int(cleaned) { ints.append(n) }
        }
        guard ints.count >= 2 else { return nil }
        return (ints[0], ints[1])
    }

    private static func extractTLCDiameter(from line: String) -> Int? {
        guard let prefix = line.range(of: "The depth of the complete state graph search is ") else { return nil }
        let rest = line[prefix.upperBound...].trimmingCharacters(in: CharacterSet(charactersIn: ". \t\r"))
        return Int(rest)
    }

    private static func countOccurrences(of needle: String, in haystack: String) -> Int {
        var count = 0
        var start = haystack.startIndex
        while let hit = haystack.range(of: needle, range: start ..< haystack.endIndex) {
            count += 1
            start = hit.upperBound
        }
        return count
    }
}
