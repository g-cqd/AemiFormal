public import FormalSupport

/// Iterative `.cfg` configuration reader for TLC (Roadmap 0010 + 0019).
///
/// Parses `SPECIFICATION`, `INIT`, `NEXT`, `INVARIANT`, `PROPERTY`, `CONSTRAINT`, `VIEW`, `CONSTANT`, and `CHECK_DEADLOCK`.
public struct TLAConfig: Hashable, Sendable {
    public var specName: String?
    public var initName: String?
    public var nextName: String?
    public var invariants: [String]
    /// Temporal liveness or box-action properties (`PROPERTIES`).
    public var properties: [String]
    /// State-space pruning predicates (`CONSTRAINT` / `CONSTRAINTS`).
    public var constraints: [String]
    /// Optional state-abstraction projection operator (`VIEW`) for fingerprinting.
    public var viewName: String?
    /// Optional symmetry permutation set operator (`SYMMETRY`) for canonical state reduction.
    public var symmetryName: String?
    public var constants: [String: String]
    public var checkDeadlock: Bool

    public init(
        specName: String? = nil,
        initName: String? = nil,
        nextName: String? = nil,
        invariants: [String] = [],
        properties: [String] = [],
        constraints: [String] = [],
        viewName: String? = nil,
        symmetryName: String? = nil,
        constants: [String: String] = [:],
        checkDeadlock: Bool = true
    ) {
        self.specName = specName
        self.initName = initName
        self.nextName = nextName
        self.invariants = invariants
        self.properties = properties
        self.constraints = constraints
        self.viewName = viewName
        self.symmetryName = symmetryName
        self.constants = constants
        self.checkDeadlock = checkDeadlock
    }

    // swiftlint:disable:next cyclomatic_complexity
    public static func parse(_ text: String, budget: inout Budget) throws(TLAError) -> TLAConfig {
        do { try budget.checkBytes(text.utf8.count, operation: "TLAConfig.parse") } catch { throw .limit(error) }
        var config = TLAConfig()
        enum Section { case none, invariants, constants, properties, constraints }
        var section = Section.none
        let lines = text.split(separator: "\n", omittingEmptySubsequences: false)

        for (idx, raw) in lines.enumerated() {
            let lineNo = idx + 1
            do { try budget.consumeSteps(operation: "TLAConfig.parse") } catch { throw .limit(error) }
            let withoutComment = stripLineComment(String(raw))
            let parts = withoutComment.split(whereSeparator: \.isWhitespace).map(String.init)
            guard !parts.isEmpty else { continue }

            switch parts[0] {
                case "SPECIFICATION":
                    guard parts.count >= 2 else {
                        throw .configError(line: lineNo, message: "SPECIFICATION requires a name")
                    }
                    config.specName = parts[1]
                    section = .none
                case "PROPERTY", "PROPERTIES":
                    section = .properties
                    for name in parts.dropFirst() { config.properties.append(name) }
                case "CONSTRAINT", "CONSTRAINTS":
                    section = .constraints
                    for name in parts.dropFirst() { config.constraints.append(name) }
                case "VIEW":
                    guard parts.count >= 2 else { throw .configError(line: lineNo, message: "VIEW requires a name") }
                    config.viewName = parts[1]
                    section = .none
                case "SYMMETRY":
                    guard parts.count >= 2 else {
                        throw .configError(line: lineNo, message: "SYMMETRY requires a name")
                    }
                    config.symmetryName = parts[1]
                    section = .none
                case "INIT":
                    guard parts.count >= 2 else { throw .configError(line: lineNo, message: "INIT requires a name") }
                    config.initName = parts[1]
                    section = .none
                case "NEXT":
                    guard parts.count >= 2 else { throw .configError(line: lineNo, message: "NEXT requires a name") }
                    config.nextName = parts[1]
                    section = .none
                case "INVARIANT", "INVARIANTS":
                    section = .invariants
                    for name in parts.dropFirst() { config.invariants.append(name) }
                case "CONSTANT", "CONSTANTS":
                    section = .constants
                    if parts.count >= 2 {
                        let rest = parts.dropFirst().joined(separator: " ")
                        guard let (k, v) = parseConstantBinding(rest) else {
                            throw .configError(line: lineNo, message: "expected `Name = Value` under CONSTANT")
                        }
                        config.constants[k] = v
                    }
                case "CHECK_DEADLOCK":
                    guard parts.count >= 2 else {
                        throw .configError(line: lineNo, message: "CHECK_DEADLOCK requires TRUE or FALSE")
                    }
                    config.checkDeadlock = parts[1].uppercased() != "FALSE"
                    section = .none
                default:
                    switch section {
                        case .invariants:
                            config.invariants.append(parts[0])
                        case .properties:
                            config.properties.append(parts[0])
                        case .constraints:
                            config.constraints.append(parts[0])
                        case .constants:
                            let joined = parts.joined(separator: " ")
                            guard let (k, v) = parseConstantBinding(joined) else {
                                throw .configError(line: lineNo, message: "expected `Name = Value` under CONSTANTS")
                            }
                            config.constants[k] = v
                        case .none:
                            throw .configError(line: lineNo, message: "unexpected directive `\(parts[0])`")
                    }
            }
        }
        return config
    }

    /// Parses `Name = Value` or `Name=Value` (with or without whitespace around `=`).
    private static func parseConstantBinding(_ text: String) -> (String, String)? {
        guard let eqIdx = text.firstIndex(of: "=") else { return nil }
        let lhs = trimWhitespace(text[..<eqIdx])
        let rhs = trimWhitespace(text[text.index(after: eqIdx)...])
        guard !lhs.isEmpty, !rhs.isEmpty, !lhs.contains(where: \.isWhitespace) else { return nil }
        return (lhs, rhs)
    }

    private static func trimWhitespace(_ slice: Substring) -> String {
        var s = slice
        while let f = s.first, f.isWhitespace { s = s.dropFirst() }
        while let l = s.last, l.isWhitespace { s = s.dropLast() }
        return String(s)
    }

    private static func stripLineComment(_ line: String) -> String {
        let bytes = [UInt8](line.utf8)
        var i = 0
        while i + 1 < bytes.count {
            if bytes[i] == 0x5C && bytes[i + 1] == 0x2A {
                return String(decoding: bytes[..<i], as: UTF8.self)
            }
            i += 1
        }
        return line
    }
}
