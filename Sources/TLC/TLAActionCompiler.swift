public import FormalSupport
public import TLACore

/// Compiles a TLA+ `Next` action into a ``TLACompiledAction`` with pre-resolved variable slots
/// and compiled ``TLABytecodeProgram`` guards/assignments (ADR-0003: strictly iterative).
///
/// Returns `nil` for actions that require the general tree-walk enumerator (e.g. `\E`, `CASE`,
/// `LET`, primed-RHS dependencies, or parameterized action calls), allowing seamless fallback.
public enum TLAActionCompiler {
    public static func compile(
        actionExprID: Int,
        in module: TLAModule,
        constants: [String: TLAValue],
        budget: inout Budget
    ) -> TLACompiledAction? {
        guard !module.variables.isEmpty else { return nil }
        var varSlots: [String: Int] = [:]
        for (i, v) in module.variables.enumerated() { varSlots[v] = i }

        guard let disjunctExprs = expandDisjuncts(actionExprID, in: module) else { return nil }
        var compiledDisjuncts: [[TLACompiledAction.Step]] = []
        compiledDisjuncts.reserveCapacity(disjunctExprs.count)

        for dExpr in disjunctExprs {
            guard
                let steps = compileDisjunct(
                    dExpr,
                    in: module,
                    constants: constants,
                    varSlots: varSlots,
                    budget: &budget
                )
            else {
                return nil
            }
            compiledDisjuncts.append(steps)
        }
        return TLACompiledAction(variableNames: module.variables, disjuncts: compiledDisjuncts)
    }

    private static func expandDisjuncts(_ rootID: Int, in module: TLAModule) -> [Int]? {
        var stack: [Int] = [rootID]
        var out: [Int] = []
        var visitedDefs: Set<String> = []
        while let cur = stack.popLast() {
            guard cur >= 0, cur < module.exprs.count else { return nil }
            switch module.exprs[cur] {
                case .binary(.or, let l, let r):
                    stack.append(r)
                    stack.append(l)
                case .ident(let name):
                    if let def = module.definitions[name], def.parameters.isEmpty {
                        guard visitedDefs.insert(name).inserted else { return nil }
                        stack.append(def.body)
                    } else {
                        out.append(cur)
                    }
                default:
                    out.append(cur)
            }
        }
        return out
    }

    private static func collectConjuncts(_ rootID: Int, in module: TLAModule) -> [Int]? {
        var stack: [Int] = [rootID]
        var conjuncts: [Int] = []
        var visitedDefs: Set<String> = []
        while let cur = stack.popLast() {
            guard cur >= 0, cur < module.exprs.count else { return nil }
            switch module.exprs[cur] {
                case .binary(.and, let l, let r):
                    stack.append(r)
                    stack.append(l)
                case .ident(let name):
                    if let def = module.definitions[name], def.parameters.isEmpty {
                        guard visitedDefs.insert(name).inserted else { return nil }
                        stack.append(def.body)
                    } else {
                        conjuncts.append(cur)
                    }
                case .binary(.or, _, _), .exists, .ifThenElse, .letIn, .caseExpr, .call:
                    return nil
                default:
                    conjuncts.append(cur)
            }
        }
        return conjuncts
    }

    // swiftlint:disable:next cyclomatic_complexity function_body_length
    private static func compileDisjunct(
        _ rootID: Int,
        in module: TLAModule,
        constants: [String: TLAValue],
        varSlots: [String: Int],
        budget: inout Budget
    ) -> [TLACompiledAction.Step]? {
        guard let conjuncts = collectConjuncts(rootID, in: module) else { return nil }

        var guards: [TLACompiledAction.Step] = []
        var assigns: [TLACompiledAction.Step] = []
        var unchangedSlots: [Int] = []
        var assignedCount = [Int](repeating: 0, count: module.variables.count)

        for cid in conjuncts {
            switch module.exprs[cid] {
                case .unchanged(let names):
                    for n in names {
                        guard let slot = varSlots[n] else { return nil }
                        unchangedSlots.append(slot)
                        assignedCount[slot] += 1
                    }
                case .binary(.eq, let lhs, let rhs):
                    if case .primed(let name) = module.exprs[lhs], let slot = varSlots[name] {
                        if containsPrimed(rhs, in: module) { return nil }
                        guard
                            let prog = try? TLABytecodeCompiler.compile(
                                exprID: rhs,
                                in: module,
                                constants: constants,
                                budget: &budget
                            )
                        else { return nil }
                        assigns.append(.assignEq(slot: slot, expr: prog))
                        assignedCount[slot] += 1
                    } else {
                        if containsPrimed(cid, in: module) { return nil }
                        guard
                            let prog = try? TLABytecodeCompiler.compile(
                                exprID: cid,
                                in: module,
                                constants: constants,
                                budget: &budget
                            )
                        else { return nil }
                        guards.append(.guardExpr(prog))
                    }
                case .binary(.mem, let lhs, let rhs):
                    if case .primed(let name) = module.exprs[lhs], let slot = varSlots[name] {
                        if containsPrimed(rhs, in: module) { return nil }
                        guard
                            let prog = try? TLABytecodeCompiler.compile(
                                exprID: rhs,
                                in: module,
                                constants: constants,
                                budget: &budget
                            )
                        else { return nil }
                        assigns.append(.assignIn(slot: slot, setExpr: prog))
                        assignedCount[slot] += 1
                    } else {
                        if containsPrimed(cid, in: module) { return nil }
                        guard
                            let prog = try? TLABytecodeCompiler.compile(
                                exprID: cid,
                                in: module,
                                constants: constants,
                                budget: &budget
                            )
                        else { return nil }
                        guards.append(.guardExpr(prog))
                    }
                default:
                    if containsPrimed(cid, in: module) { return nil }
                    guard
                        let prog = try? TLABytecodeCompiler.compile(
                            exprID: cid,
                            in: module,
                            constants: constants,
                            budget: &budget
                        )
                    else { return nil }
                    guards.append(.guardExpr(prog))
            }
        }

        // Every variable must be assigned exactly once on the fast path (guarantees total next state).
        for c in assignedCount where c != 1 { return nil }

        // Put guards FIRST so failing disjuncts reject immediately before computing any assignments!
        var steps = guards
        steps.append(contentsOf: assigns)
        if !unchangedSlots.isEmpty { steps.append(.unchanged(unchangedSlots)) }
        return steps
    }

    private static func containsPrimed(_ exprID: Int, in module: TLAModule) -> Bool {
        var stack: [Int] = [exprID]
        var seenDefs: Set<String> = []
        while let cur = stack.popLast() {
            guard cur >= 0, cur < module.exprs.count else { continue }
            switch module.exprs[cur] {
                case .primed, .unchanged: return true
                case .ident(let n):
                    if let def = module.definitions[n], def.parameters.isEmpty, seenDefs.insert(n).inserted {
                        stack.append(def.body)
                    }
                case .unary(_, let a), .fieldAccess(let a, _), .boxAction(let a, _):
                    stack.append(a)
                case .binary(_, let l, let r), .funcSet(let l, let r), .funcApply(let l, let r),
                    .letIn(_, let l, let r), .setFilter(_, let l, let r), .funcLiteral(_, let l, let r),
                    .exists(_, let l, let r), .forall(_, let l, let r), .choose(_, let l, let r):
                    stack.append(l)
                    stack.append(r)
                case .ifThenElse(let a, let b, let c), .funcExcept(let a, let b, let c):
                    stack.append(a)
                    stack.append(b)
                    stack.append(c)
                case .setLiteral(let xs), .tupleLiteral(let xs), .call(_, let xs):
                    stack.append(contentsOf: xs)
                case .recordLiteral(let fs):
                    for f in fs { stack.append(f.expr) }
                case .caseExpr(let arms):
                    for arm in arms {
                        if let c = arm.condition { stack.append(c) }
                        stack.append(arm.body)
                    }
                default: break
            }
        }
        return false
    }
}
