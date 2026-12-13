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
        let ran = try executeScript(script: script, formatText: true, recordProof: false, budget: &budget)
        return (ran.results, ran.output)
    }

    /// Checks a single ``SMTScript`` and returns its last verdict plus structured variable
    /// assignments when satisfiable.
    public static func checkModel(
        script: SMTScript,
        budget: inout Budget
    ) throws(SATError) -> (result: SMTCheckResult, model: [String: SMTModelValue]) {
        let ran = try executeScript(script: script, formatText: false, recordProof: false, budget: &budget)
        return (ran.results.last ?? .unsat, ran.lastModel)
    }

    /// Parses and checks an SMT-LIB2 script with full RUP proof recording and independent
    /// ``RUPChecker`` verification on every UNSAT result.
    public static func checkCertified(
        source: String,
        budget: inout Budget
    ) throws(SATError) -> SMTCertifiedResult {
        let script = try SMTLibParser.parse(source, budget: &budget)
        return try checkCertified(script: script, budget: &budget)
    }

    /// Checks a parsed ``SMTScript`` with full RUP proof recording and independent ``RUPChecker``
    /// verification on UNSAT, removing the CDCL solver from the Trusted Computing Base.
    public static func checkCertified(
        script: SMTScript,
        budget: inout Budget
    ) throws(SATError) -> SMTCertifiedResult {
        let ran = try executeScript(script: script, formatText: false, recordProof: true, budget: &budget)
        return SMTCertifiedResult(
            result: ran.results.last ?? .unsat,
            model: ran.lastModel,
            certificate: ran.lastCertificate
        )
    }

    private struct ScriptExecutionResult {
        let results: [SMTCheckResult]
        let output: String
        let lastModel: [String: SMTModelValue]
        let lastCertificate: SMTProofCertificate?
    }

    private struct StateCheckOutput {
        let result: SMTCheckResult
        let model: [String: SMTModelValue]
        let sortedDecls: [(key: String, value: SMTSort)]
        let certificate: SMTProofCertificate?
    }

    private static func executeScript(
        script: SMTScript,
        formatText: Bool,
        recordProof: Bool,
        budget: inout Budget
    ) throws(SATError) -> ScriptExecutionResult {
        var scopes: [ScopeFrame] = [ScopeFrame()]
        var state = ActiveState()
        var results: [SMTCheckResult] = []
        var outputLines: [String] = []
        var lastModelText: String?
        var lastModelValues: [String: SMTModelValue] = [:]
        var lastCertificate: SMTProofCertificate?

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
                    let checked = try checkStateModel(
                        state,
                        terms: script.terms,
                        recordProof: recordProof,
                        budget: &budget
                    )
                    results.append(checked.result)
                    lastModelValues = checked.model
                    lastCertificate = checked.certificate
                    if formatText {
                        outputLines.append(checked.result.rawValue)
                        lastModelText =
                            checked.result == .sat
                            ? formatModel(sortedDecls: checked.sortedDecls, values: checked.model) : nil
                    }
                case .getModel:
                    if formatText, let lastModelText { outputLines.append(lastModelText) }
                case .getValue(let names):
                    if formatText, lastModelText != nil {
                        let pairs = names.compactMap { n -> String? in
                            lastModelValues[n].map { "(\(n) \($0.smtLiteral))" }
                        }
                        outputLines.append("(" + pairs.joined(separator: " ") + ")")
                    }
            }
        }
        let output = outputLines.isEmpty ? "" : outputLines.joined(separator: "\n") + "\n"
        return ScriptExecutionResult(
            results: results,
            output: output,
            lastModel: lastModelValues,
            lastCertificate: lastCertificate
        )
    }

    private static func checkStateModel(
        _ active: ActiveState,
        terms: [SMTTerm],
        recordProof: Bool,
        budget: inout Budget
    ) throws(SATError) -> StateCheckOutput {
        let sortedDecls = active.declared.sorted(by: { $0.key < $1.key })
        let effectiveTerms: [SMTTerm]
        let effectiveAssertions: [Int]
        if !recordProof && active.ufDefs.isEmpty {
            let simplified = try simplifyAssertions(terms: terms, assertions: active.assertions, budget: &budget)
            if simplified.triviallyUnsat {
                return StateCheckOutput(result: .unsat, model: [:], sortedDecls: sortedDecls, certificate: nil)
            }
            effectiveTerms = simplified.terms
            effectiveAssertions = simplified.assertions
        } else {
            effectiveTerms = terms
            effectiveAssertions = active.assertions
        }
        var evalCtx = EvalContext(
            terms: effectiveTerms,
            env: [:],
            blaster: BitBlaster(recordProof: recordProof),
            theory: TheoryContext(ufDecls: active.ufDecls, ufDefs: active.ufDefs),
            budget: budget
        )
        let activeWidths =
            recordProof
            ? [:]
            : inferActiveBitWidths(
                terms: effectiveTerms,
                assertions: effectiveAssertions,
                declared: active.declared
            )
        for (name, sort) in sortedDecls {
            switch sort {
                case .bool:
                    evalCtx.env[name] = .bool(try evalCtx.blaster.aig.freshLiteral(budget: &evalCtx.budget))
                case .bitVec(let w):
                    if let activeBits = activeWidths[name], activeBits < w {
                        var bits = try evalCtx.blaster.freshBV(width: activeBits, budget: &evalCtx.budget)
                        bits.append(contentsOf: repeatElement(evalCtx.blaster.aig.falseLit, count: w - activeBits))
                        evalCtx.env[name] = .bv(bits)
                    } else {
                        evalCtx.env[name] = .bv(try evalCtx.blaster.freshBV(width: w, budget: &evalCtx.budget))
                    }
                case .array(let idx, let elem):
                    evalCtx.env[name] = .array(evalCtx.theory.freshArray(index: idx, element: elem))
            }
        }
        for termID in effectiveAssertions {
            let val = try evalTerm(termID, context: &evalCtx)
            guard case .bool(let lit) = val else {
                throw .typeError("asserted term does not have Bool sort")
            }
            evalCtx.blaster.aig.assertTrue(lit)
        }
        let solveRes = try evalCtx.blaster.aig.solver.solve(budget: &evalCtx.budget)
        budget = evalCtx.budget
        return buildStateCheckOutput(
            solveRes: solveRes,
            sortedDecls: sortedDecls,
            evalCtx: evalCtx,
            recordProof: recordProof
        )
    }

    private static func buildStateCheckOutput(
        solveRes: SATResult,
        sortedDecls: [(key: String, value: SMTSort)],
        evalCtx: EvalContext,
        recordProof: Bool
    ) -> StateCheckOutput {
        switch solveRes {
            case .sat(let satModel):
                var values: [String: SMTModelValue] = [:]
                for (name, sort) in sortedDecls {
                    guard let val = evalCtx.env[name] else { continue }
                    switch (sort, val) {
                        case (.bool, .bool(let lit)):
                            let raw = satModel[lit.variable]
                            values[name] = .bool(lit.isNegated ? !raw : raw)
                        case (.bitVec, .bv(let bits)):
                            let bools = bits.map { lit -> Bool in
                                let raw = satModel[lit.variable]
                                return lit.isNegated ? !raw : raw
                            }
                            values[name] = .bv(bools)
                        default:
                            break
                    }
                }
                return StateCheckOutput(result: .sat, model: values, sortedDecls: sortedDecls, certificate: nil)
            case .unsat(let rupProof):
                let cert: SMTProofCertificate?
                if recordProof {
                    let orig = evalCtx.blaster.aig.solver.originalClauses
                    let ok = RUPChecker.verify(originalClauses: orig, proof: rupProof)
                    cert = SMTProofCertificate(
                        originalClauseCount: orig.count,
                        proofStepCount: rupProof.count,
                        verifiedByRUP: ok,
                        rupProof: rupProof
                    )
                } else {
                    cert = nil
                }
                return StateCheckOutput(result: .unsat, model: [:], sortedDecls: sortedDecls, certificate: cert)
        }
    }

    private static func formatModel(
        sortedDecls: [(key: String, value: SMTSort)],
        values: [String: SMTModelValue]
    ) -> String {
        var lines = ["("]
        for (name, sort) in sortedDecls {
            guard let val = values[name] else { continue }
            switch (sort, val) {
                case (.bool, .bool):
                    lines.append("  (define-fun |\(name)| () Bool \(val.smtLiteral))")
                case (.bitVec(let w), .bv):
                    lines.append("  (define-fun |\(name)| () (_ BitVec \(w)) \(val.smtLiteral))")
                default:
                    break
            }
        }
        lines.append(")")
        return lines.joined(separator: "\n")
    }
}
