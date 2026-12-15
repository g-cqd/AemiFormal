internal import FormalSAT
public import FormalSupport
public import TLACore

extension SymbolicEncoder {
    /// Verifies that every disjunctive branch AND every sensitive integer comparison in `exprIDs`
    /// is sound over mathematical `Z` rather than silently emptied by the finite signed bit-vector
    /// range (Report #14 A `P1Disj`/`S4DisjNext`, Report #16 §2 `A1SplitDiv`/`A4Mod`).
    ///
    /// Checks BOTH:
    /// 1. Every individual disjunct of a top-level `\/` (after expanding zero-arg definitions) that
    ///    contains `\div`, `%`, `*`, or a large literal must be satisfiable in signed `bitWidth`!
    ///    (Catches `A1SplitDiv`: `(y = x \div 32 /\ y \div 32 > 600)` and `A4Mod`: `(y > 19000 /\ x % 32 = 0)`
    ///    where each conjunct alone is SAT but their conjunction is emptied by 16/20-bit bounds!)
    /// 2. Every individual sensitive comparison inside `IF`/nested formulas must also be satisfiable.
    public static func hasTruncatedIntegerPredicate(
        exprIDs: [Int],
        module: TLAModule,
        sorts: [String: SymbolicSort],
        config: SymbolicConfig,
        budget: inout Budget
    ) throws(SymbolicError) -> Bool {
        let disjuncts = collectSensitiveDisjuncts(exprIDs: exprIDs, module: module, bitWidth: config.bitWidth)
        let preds = collectSensitiveComparisons(exprIDs: exprIDs, module: module, bitWidth: config.bitWidth)
        var toCheck: [Int] = []
        var seen: Set<Int> = []
        for id in disjuncts + preds where seen.insert(id).inserted { toCheck.append(id) }
        guard !toCheck.isEmpty else { return false }
        for predID in toCheck {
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

    private static func collectSensitiveDisjuncts(
        exprIDs: [Int],
        module: TLAModule,
        bitWidth: Int
    ) -> [Int] {
        let safeLitLimit = bitWidth >= 64 ? (Int.max / 16) : (1 << max(2, bitWidth - 4))
        var out: [Int] = []
        var stack = exprIDs
        var expandedDefs: Set<String> = []
        while let id = stack.popLast() {
            guard id >= 0, id < module.exprs.count else { continue }
            switch module.exprs[id] {
                case .binary(.or, let l, let r):
                    stack.append(r)
                    stack.append(l)
                case .ident(let name):
                    if let def = module.definitions[name], def.parameters.isEmpty,
                        expandedDefs.insert(name).inserted
                    {
                        stack.append(def.body)
                    }
                default:
                    if containsScalingOrLargeLit(exprID: id, module: module, safeLitLimit: safeLitLimit) {
                        out.append(id)
                    }
            }
        }
        return out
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
