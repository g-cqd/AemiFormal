internal import FormalSAT
public import FormalSupport
public import TLACore

extension SymbolicEncoder {
    /// Verifies that every integer comparison inside a formula is sound over mathematical `Z`
    /// rather than silently emptied by the finite signed bit-vector range (Report #14 A: `P1Disj`,
    /// `P15IfDisj`, `P16LocalDef`, `S4DisjNext`).
    ///
    /// Specifically, when an expression contains a signed division/multiplication/constant comparison
    /// (e.g. `x \div 1024 > 600`), that disjunct or `IF` condition can become vacuously `FALSE` at
    /// 16-bit and 20-bit while being satisfiable over `Z` (`x = 615424`)!
    ///
    /// This iterative check walks the expanded AST (including `IF`, `\/`, `/\`, local definitions)
    /// and collects every atomic comparison (`=`, `#`, `<`, `<=`, `>`, `>=`) that contains any
    /// `\div`, `%`, or `*` operator (or literal whose magnitude exceeds `2^(w-4)`). For each such
    /// non-linear / scaling predicate `P`, if `P` is `UNSAT` in signed `w`-bit arithmetic, we flag
    /// the formula as potentially bit-width-truncated (inconclusive — never falsely `PROVED` over `Z`)!
    public static func hasTruncatedIntegerPredicate(
        exprIDs: [Int],
        module: TLAModule,
        sorts: [String: SymbolicSort],
        config: SymbolicConfig,
        budget: inout Budget
    ) throws(SymbolicError) -> Bool {
        let preds = collectSensitiveComparisons(exprIDs: exprIDs, module: module, bitWidth: config.bitWidth)
        guard !preds.isEmpty else { return false }
        for predID in preds {
            var b = SymbolicTermBuilder()
            b.declareStepVariables(variables: module.variables, sorts: sorts, step: 0)
            b.declareStepVariables(variables: module.variables, sorts: sorts, step: 1)
            let req = SymbolicEncoder.Request(
                exprID: predID,
                module: module,
                sorts: sorts,
                config: config,
                currentStep: 0,
                nextStep: 1
            )
            let enc = try SymbolicEncoder.encodeChecked(req, builder: &b, budget: &budget)
            // Check BOTH that `pred` is satisfiable inside the bit-width AND that `pred` does NOT
            // merely rely on overflowing subexpressions (if `pred` is UNSAT at `bitWidth`, it may
            // still be SAT over mathematical Z, e.g., `x \div 1024 > 600`!).
            b.assertTerm(enc.formula)
            let sat: SMTCheckResult
            do {
                sat = try SMTSolver.checkModel(script: b.buildCheckSat(), budget: &budget).0
            } catch {
                throw .solverFailed(error)
            }
            if sat != .sat {
                return true
            }
        }
        return false
    }

    /// Collects all comparison AST nodes (including inside `\/`, `IF`, and expanded definitions)
    /// that contain `\div`, `%`, or `*` over non-constant terms, or large integer literals.
    private static func collectSensitiveComparisons(
        exprIDs: [Int],
        module: TLAModule,
        bitWidth: Int
    ) -> [Int] {
        let safeLitLimit = bitWidth >= 64 ? (Int.max / 16) : (1 << max(2, bitWidth - 4))
        var out: [Int] = []
        var seen: Set<Int> = []
        var stack: [Int] = exprIDs
        var expandedDefs: Set<String> = []
        while let id = stack.popLast() {
            if !seen.insert(id).inserted { continue }
            guard id >= 0, id < module.exprs.count else { continue }
            switch module.exprs[id] {
                case .binary(let op, let l, let r):
                    switch op {
                        case .eq, .neq, .lt, .le, .gt, .ge:
                            if containsScalingOrLargeLit(
                                exprID: id,
                                module: module,
                                safeLitLimit: safeLitLimit
                            ) {
                                out.append(id)
                            }
                        default:
                            stack.append(l)
                            stack.append(r)
                    }
                case .unary(_, let a), .fieldAccess(let a, _), .boxAction(let a, _):
                    stack.append(a)
                case .ifThenElse(let c, let t, let e), .funcExcept(let c, let t, let e):
                    stack.append(c)
                    stack.append(t)
                    stack.append(e)
                case .caseExpr(let arms):
                    for arm in arms {
                        if let c = arm.condition { stack.append(c) }
                        stack.append(arm.body)
                    }
                case .ident(let name):
                    if let def = module.definitions[name], def.parameters.isEmpty,
                        expandedDefs.insert(name).inserted
                    {
                        stack.append(def.body)
                    }
                case .call(let name, let args):
                    stack.append(contentsOf: args)
                    if let def = module.definitions[name] {
                        // Parameterized definition like `Big(x) == x \div 1024 > 600`!
                        if containsScalingOrLargeLit(
                            exprID: def.body,
                            module: module,
                            safeLitLimit: safeLitLimit
                        ) {
                            out.append(id)
                        } else if expandedDefs.insert(name).inserted {
                            stack.append(def.body)
                        }
                    }
                case .letIn(_, let v, let body), .setFilter(_, let v, let body), .funcLiteral(_, let v, let body),
                    .exists(_, let v, let body), .forall(_, let v, let body), .choose(_, let v, let body),
                    .funcSet(let v, let body), .funcApply(let v, let body):
                    stack.append(v)
                    stack.append(body)
                case .setLiteral(let xs), .tupleLiteral(let xs):
                    stack.append(contentsOf: xs)
                case .recordLiteral(let fields):
                    for f in fields { stack.append(f.expr) }
                case .bool, .int, .string, .primed, .unchanged:
                    break
            }
        }
        return out
    }

    private static func containsScalingOrLargeLit(
        exprID: Int,
        module: TLAModule,
        safeLitLimit: Int
    ) -> Bool {
        var stack = [exprID]
        var visited: Set<Int> = []
        while let id = stack.popLast() {
            if !visited.insert(id).inserted { continue }
            guard id >= 0, id < module.exprs.count else { continue }
            switch module.exprs[id] {
                case .int(let n):
                    if abs(n) >= safeLitLimit { return true }
                case .binary(let op, let l, let r):
                    if op == .div || op == .mod || op == .mul { return true }
                    stack.append(l)
                    stack.append(r)
                case .unary(_, let a), .fieldAccess(let a, _), .boxAction(let a, _):
                    stack.append(a)
                case .ifThenElse(let c, let t, let e), .funcExcept(let c, let t, let e):
                    stack.append(c)
                    stack.append(t)
                    stack.append(e)
                case .call(let name, let args):
                    stack.append(contentsOf: args)
                    if let def = module.definitions[name] { stack.append(def.body) }
                case .ident(let name):
                    if let def = module.definitions[name], def.parameters.isEmpty { stack.append(def.body) }
                default:
                    break
            }
        }
        return false
    }
}
