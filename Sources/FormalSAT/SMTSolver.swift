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
        return try run(script: script, budget: &budget)
    }

    /// Executes a parsed ``SMTScript``, returning one ``SMTCheckResult`` per `(check-sat)`.
    public static func run(script: SMTScript, budget: inout Budget) throws(SATError) -> [SMTCheckResult] {
        var scopes: [ScopeFrame] = [ScopeFrame()]
        var declared: [String: SMTSort] = [:]
        var results: [SMTCheckResult] = []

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
                    let verdict = try checkAssertions(
                        activeAssertions,
                        declared: declared,
                        terms: script.terms,
                        budget: &budget
                    )
                    results.append(verdict)
            }
        }
        return results
    }

    private static func checkAssertions(
        _ assertionIDs: [Int],
        declared: [String: SMTSort],
        terms: [SMTTerm],
        budget: inout Budget
    ) throws(SATError) -> SMTCheckResult {
        var blaster = BitBlaster()
        var env: [String: BitValue] = [:]
        for (name, sort) in declared.sorted(by: { $0.key < $1.key }) {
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
            case .sat: return .sat
            case .unsat: return .unsat
        }
    }
}
