public import FormalSupport

/// Native pure-Swift `QF_BV` / `QF_ABV` / `QF_UF` / `QF_AUFBV` SMT-LIB2 solver backed by
/// ``BitBlaster`` and ``CDCLSolver`` (Roadmap 0026).
public enum SMTSolver {
    enum BitValue {
        case bool(SATLiteral)
        case bv([SATLiteral])
        case array(ArrayState)

        var asScalar: ScalarValue? {
            switch self {
                case .bool(let l): return .bool(l)
                case .bv(let b): return .bv(b)
                case .array: return nil
            }
        }
    }

    private struct ScopeFrame {
        var constNames: [String] = []
        var funNames: [String] = []
        var defNames: [String] = []
        var assertions: [Int] = []
    }

    private struct ActiveState {
        var declared: [String: SMTSort] = [:]
        var ufDecls: [String: FuncDecl] = [:]
        var ufDefs: [String: FuncDef] = [:]
        var assertions: [Int] = []
    }

    private static let supportedLogics: Set<String> = ["QF_BV", "QF_ABV", "QF_UF", "QF_AUFBV", "ALL"]

    /// Parses and executes a complete SMT-LIB2 script, returning one ``SMTCheckResult`` per `(check-sat)`.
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
        var state = ActiveState()
        var results: [SMTCheckResult] = []
        var outputLines: [String] = []
        var lastModel: String?

        for cmd in script.commands {
            switch cmd {
                case .setLogic(let logic):
                    guard supportedLogics.contains(logic) else {
                        throw .unsupportedOperator("logic `\(logic)` (supported: QF_BV, QF_ABV, QF_UF, QF_AUFBV)")
                    }
                case .declareConst(let name, let sort):
                    state.declared[name] = sort
                    scopes[scopes.count - 1].constNames.append(name)
                case .declareFun(let name, let params, let result):
                    state.ufDecls[name] = FuncDecl(params: params, result: result)
                    scopes[scopes.count - 1].funNames.append(name)
                case .defineFun(let name, let params, let result, let body):
                    state.ufDefs[name] = FuncDef(params: params, result: result, body: body)
                    scopes[scopes.count - 1].defNames.append(name)
                case .assert(let termID):
                    scopes[scopes.count - 1].assertions.append(termID)
                case .push(let count):
                    for _ in 0 ..< count { scopes.append(ScopeFrame()) }
                case .pop(let count):
                    guard count < scopes.count else { throw .parseError("SMT pop exceeds push depth") }
                    for _ in 0 ..< count {
                        let popped = scopes.removeLast()
                        for n in popped.constNames { state.declared.removeValue(forKey: n) }
                        for n in popped.funNames { state.ufDecls.removeValue(forKey: n) }
                        for n in popped.defNames { state.ufDefs.removeValue(forKey: n) }
                    }
                case .checkSat:
                    state.assertions = scopes.flatMap(\.assertions)
                    let (verdict, modelText) = try checkState(state, terms: script.terms, budget: &budget)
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

    private static func checkState(
        _ active: ActiveState,
        terms: [SMTTerm],
        budget: inout Budget
    ) throws(SATError) -> (SMTCheckResult, String?) {
        let sortedDecls = active.declared.sorted(by: { $0.key < $1.key })
        var evalCtx = EvalContext(
            terms: terms,
            env: [:],
            blaster: BitBlaster(),
            theory: TheoryContext(ufDecls: active.ufDecls, ufDefs: active.ufDefs),
            budget: budget
        )
        for (name, sort) in sortedDecls {
            switch sort {
                case .bool:
                    evalCtx.env[name] = .bool(try evalCtx.blaster.aig.freshLiteral(budget: &evalCtx.budget))
                case .bitVec(let w):
                    evalCtx.env[name] = .bv(try evalCtx.blaster.freshBV(width: w, budget: &evalCtx.budget))
                case .array(let idx, let elem):
                    evalCtx.env[name] = .array(evalCtx.theory.freshArray(index: idx, element: elem))
            }
        }
        for termID in active.assertions {
            let val = try evalTerm(termID, context: &evalCtx)
            guard case .bool(let lit) = val else {
                throw .typeError("asserted term does not have Bool sort")
            }
            evalCtx.blaster.aig.assertTrue(lit)
        }
        let solveRes = try evalCtx.blaster.aig.solver.solve(budget: &evalCtx.budget)
        budget = evalCtx.budget
        switch solveRes {
            case .sat(let model):
                return (.sat, formatModel(sortedDecls: sortedDecls, env: evalCtx.env, satModel: model))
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
