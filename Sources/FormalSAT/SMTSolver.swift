public import FormalSupport

/// Native pure-Swift `QF_BV` SMT-LIB2 solver backed by ``BitBlaster`` and ``CDCLSolver`` (Roadmap 0026).
public enum SMTSolver {
    enum BitValue {
        case bool(SATLiteral)
        case bv([SATLiteral])
    }

    private struct ScopeFrame {
        var constNames: [String] = []
        var assertions: [Int] = []
    }

    /// Parses and executes a complete `QF_BV` SMT-LIB2 script, returning one ``SMTCheckResult``
    /// per `(check-sat)` command in script order.
    public static func run(source: String, budget: inout Budget) throws(SATError) -> [SMTCheckResult] {
        let script = try SMTLibParser.parse(source, budget: &budget)
        return try runWithOutput(script: script, budget: &budget).results
    }

    /// Executes a parsed ``SMTScript``, returning one ``SMTCheckResult`` per `(check-sat)`.
    public static func run(script: SMTScript, budget: inout Budget) throws(SATError) -> [SMTCheckResult] {
        try runWithOutput(script: script, budget: &budget).results
    }

    /// Parses and executes an SMT-LIB2 script, returning both per-query verdicts and Z3-compatible
    /// stdout text (including `(model ...)` blocks when `(get-model)` follows a `sat` query).
    public static func runWithOutput(
        source: String,
        budget: inout Budget
    ) throws(SATError) -> (results: [SMTCheckResult], output: String) {
        let script = try SMTLibParser.parse(source, budget: &budget)
        return try runWithOutput(script: script, budget: &budget)
    }

    public static func runWithOutput(
        script: SMTScript,
        budget: inout Budget
    ) throws(SATError) -> (results: [SMTCheckResult], output: String) {
        var scopes: [ScopeFrame] = [ScopeFrame()]
        var declared: [String: SMTSort] = [:]
        var results: [SMTCheckResult] = []
        var outputLines: [String] = []
        var lastModel: String?

        for cmd in script.commands {
            switch cmd {
                case .setLogic(let logic):
                    guard logic == "QF_BV" || logic == "ALL" else {
                        throw .unsupportedOperator("logic `\(logic)` (supported: QF_BV)")
                    }
                case .declareConst(let name, let sort):
                    declared[name] = sort
                    scopes[scopes.count - 1].constNames.append(name)
                case .assert(let termID):
                    scopes[scopes.count - 1].assertions.append(termID)
                case .push(let count):
                    for _ in 0 ..< count { scopes.append(ScopeFrame()) }
                case .pop(let count):
                    guard count < scopes.count else { throw .parseError("SMT pop exceeds push depth") }
                    for _ in 0 ..< count {
                        let popped = scopes.removeLast()
                        for name in popped.constNames { declared.removeValue(forKey: name) }
                    }
                case .checkSat:
                    let activeAssertions = scopes.flatMap(\.assertions)
                    let (verdict, modelText) = try checkAssertions(
                        activeAssertions,
                        declared: declared,
                        terms: script.terms,
                        budget: &budget
                    )
                    results.append(verdict)
                    outputLines.append(verdict.rawValue)
                    lastModel = modelText
                case .getModel:
                    if let lastModel { outputLines.append(lastModel) }
            }
        }
        let output = outputLines.isEmpty ? "" : outputLines.joined(separator: "\n") + "\n"
        return (results, output)
    }

    private static func checkAssertions(
        _ assertionIDs: [Int],
        declared: [String: SMTSort],
        terms: [SMTTerm],
        budget: inout Budget
    ) throws(SATError) -> (SMTCheckResult, String?) {
        var blaster = BitBlaster()
        var env: [String: BitValue] = [:]
        let sortedDecls = declared.sorted(by: { $0.key < $1.key })
        for (name, sort) in sortedDecls {
            switch sort {
                case .bool:
                    env[name] = .bool(try blaster.aig.freshLiteral(budget: &budget))
                case .bitVec(let w):
                    env[name] = .bv(try blaster.freshBV(width: w, budget: &budget))
            }
        }
        var memo: [Int: BitValue] = [:]
        for termID in assertionIDs {
            let val = try evalTerm(
                termID,
                terms: terms,
                env: env,
                memo: &memo,
                blaster: &blaster,
                budget: &budget
            )
            guard case .bool(let lit) = val else {
                throw .typeError("asserted term does not have Bool sort")
            }
            blaster.aig.assertTrue(lit)
        }
        switch try blaster.aig.solver.solve(budget: &budget) {
            case .sat(let model):
                return (.sat, formatModel(sortedDecls: sortedDecls, env: env, satModel: model))
            case .unsat:
                return (.unsat, nil)
        }
    }

    private static func formatModel(
        sortedDecls: [(key: String, value: SMTSort)],
        env: [String: BitValue],
        satModel: [Bool]
    ) -> String {
        var lines = ["("]
        for (name, sort) in sortedDecls {
            guard let val = env[name] else { continue }
            switch (sort, val) {
                case (.bool, .bool(let lit)):
                    let raw = satModel[lit.variable]
                    let truth = lit.isNegated ? !raw : raw
                    lines.append("  (define-fun |\(name)| () Bool \(truth ? "true" : "false"))")
                case (.bitVec(let w), .bv(let bits)):
                    let litStr = formatBVBits(bits, satModel: satModel)
                    lines.append("  (define-fun |\(name)| () (_ BitVec \(w)) \(litStr))")
                default:
                    break
            }
        }
        lines.append(")")
        return lines.joined(separator: "\n")
    }

    private static func formatBVBits(_ bits: [SATLiteral], satModel: [Bool]) -> String {
        let bools = bits.map { lit -> Bool in
            let raw = satModel[lit.variable]
            return lit.isNegated ? !raw : raw
        }
        if bools.count % 4 == 0 {
            let hexChars = Array("0123456789abcdef")
            var out = "#x"
            for nibbleStart in stride(from: bools.count - 4, through: 0, by: -4) {
                var n = 0
                if bools[nibbleStart + 3] { n |= 8 }
                if bools[nibbleStart + 2] { n |= 4 }
                if bools[nibbleStart + 1] { n |= 2 }
                if bools[nibbleStart] { n |= 1 }
                out.append(hexChars[n])
            }
            return out
        }
        var out = "#b"
        for b in bools.reversed() { out.append(b ? "1" : "0") }
        return out
    }
}
