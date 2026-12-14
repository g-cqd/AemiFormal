public import FormalSupport

/// Native pure-Swift `QF_BV` / `QF_ABV` / `QF_UF` / `QF_AUFBV` SMT-LIB2 solver backed by
/// ``BitBlaster`` and ``CDCLSolver`` (Roadmap 0026).
public enum SMTSolver {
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
    /// assignments when satisfiable. Throws if the script contains no `(check-sat)` command.
    public static func checkModel(
        script: SMTScript,
        budget: inout Budget
    ) throws(SATError) -> (result: SMTCheckResult, model: [String: SMTModelValue]) {
        let ran = try executeScript(script: script, formatText: false, recordProof: false, budget: &budget)
        guard let last = ran.results.last else {
            throw .parseError("SMT script contains no `(check-sat)` command")
        }
        return (last, ran.lastModel)
    }

    /// Parses and checks an SMT-LIB2 script with full RUP proof recording and independent
    /// ``RUPChecker`` verification on every UNSAT result.
    ///
    /// Note (H9): RUP verification certifies the CDCL SAT refutation of the bit-blasted Tseitin CNF;
    /// parsing, sort checking, bit-blasting, and array/UF encodings remain in the TCB.
    public static func checkCertified(
        source: String,
        budget: inout Budget
    ) throws(SATError) -> SMTCertifiedResult {
        let script = try SMTLibParser.parse(source, budget: &budget)
        return try checkCertified(script: script, budget: &budget)
    }

    /// Checks a parsed ``SMTScript`` with full RUP proof recording and independent ``RUPChecker``
    /// verification on UNSAT, removing the CDCL solver from the Trusted Computing Base.
    /// Throws if the script contains no `(check-sat)` command.
    public static func checkCertified(
        script: SMTScript,
        budget: inout Budget
    ) throws(SATError) -> SMTCertifiedResult {
        let ran = try executeScript(script: script, formatText: false, recordProof: true, budget: &budget)
        guard let last = ran.results.last else {
            throw .parseError("SMT script contains no `(check-sat)` command")
        }
        return SMTCertifiedResult(
            result: last,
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

    struct StateCheckOutput {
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
                    try ensureFreshDeclaration(name, in: state)
                    state.declared[name] = sort
                    scopes[scopes.count - 1].constNames.append(name)
                case .declareFun(let name, let params, let result):
                    try ensureFreshDeclaration(name, in: state)
                    state.ufDecls[name] = FuncDecl(params: params, result: result)
                    scopes[scopes.count - 1].funNames.append(name)
                case .defineFun(let name, let params, let result, let body):
                    let def = FuncDef(params: params, result: result, body: body)
                    try registerDefineFun(name: name, def: def, terms: script.terms, state: &state, budget: &budget)
                    scopes[scopes.count - 1].defNames.append(name)
                case .assert(let termID):
                    let termSort = try inferSort(term: termID, terms: script.terms, state: state, budget: &budget)
                    guard termSort == .bool else { throw .typeError("asserted term does not have Bool sort") }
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
        let defPlan =
            (recordProof || !active.ufDefs.isEmpty)
            ? DefinitionalPlan(orderedDefs: [], definedNames: [], remainingAssertions: effectiveAssertions)
            : try extractDefinitionalPlan(
                terms: effectiveTerms,
                assertions: effectiveAssertions,
                declared: active.declared,
                budget: &evalCtx.budget
            )
        for (name, sort) in sortedDecls where !defPlan.definedNames.contains(name) {
            switch sort {
                case .bool:
                    evalCtx.env[name] = .bool(try evalCtx.blaster.aig.freshLiteral(budget: &evalCtx.budget))
                case .bitVec(let w):
                    evalCtx.env[name] = .bv(try evalCtx.blaster.freshBV(width: w, budget: &evalCtx.budget))
                case .array(let idx, let elem):
                    evalCtx.env[name] = .array(evalCtx.theory.freshArray(index: idx, element: elem))
            }
        }
        // Bind acyclic definitional SSA equalities directly in `evalCtx.env` (zero fresh SAT vars & zero equality clauses!).
        for (name, rhs) in defPlan.orderedDefs {
            let val = try evalTerm(rhs, context: &evalCtx)
            if let expectedSort = active.declared[name], !val.matches(expectedSort) {
                throw .typeError("definitional equality sort mismatch for `\(name)`")
            }
            evalCtx.env[name] = val
        }
        for termID in defPlan.remainingAssertions {
            let val = try evalTerm(termID, context: &evalCtx)
            guard case .bool(let lit) = val else {
                throw .typeError("asserted term does not have Bool sort")
            }
            evalCtx.blaster.aig.assertTrue(lit)
        }
        try evalCtx.theory.finalizeArrayEqualities(blaster: &evalCtx.blaster, budget: &evalCtx.budget)
        let solveRes = try evalCtx.blaster.aig.solver.solve(budget: &evalCtx.budget)
        budget = evalCtx.budget
        return buildStateCheckOutput(
            solveRes: solveRes,
            sortedDecls: sortedDecls,
            evalCtx: evalCtx,
            recordProof: recordProof
        )
    }
}
