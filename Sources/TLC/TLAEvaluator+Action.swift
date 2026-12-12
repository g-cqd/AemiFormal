internal import FormalSupport
public import TLACore

extension TLAEvaluator {
    private struct ActionBranch {
        var todo: [Int]
        var assigned: [String: TLAValue]
        var bindings: [String: TLAValue]
    }

    private struct ActionContext {
        let currentState: [String: TLAValue]
        let isInit: Bool
    }

    /// Enumerates every initial ``TLAState`` satisfying the `Init` predicate (strictly iterative).
    public mutating func initialStates(predicate exprID: Int) throws(TLAError) -> [TLAState] {
        let partials = try enumerateStates(exprID: exprID, context: ActionContext(currentState: [:], isInit: true))
        return try finalizeStates(partials, errorVerb: "Init predicate did not assign variable")
    }

    /// Enumerates every successor ``TLAState`` reachable in one `Next` step from `state`.
    public mutating func nextStates(from state: TLAState, action exprID: Int) throws(TLAError) -> [TLAState] {
        let partials = try enumerateStates(
            exprID: exprID,
            context: ActionContext(currentState: state.values, isInit: false)
        )
        return try finalizeStates(partials, errorVerb: "Next action left unassigned variable")
    }

    private func finalizeStates(_ partials: [[String: TLAValue]], errorVerb: String) throws(TLAError) -> [TLAState] {
        guard !partials.isEmpty else { return [] }
        if partials.count == 1 {
            for v in module.variables where partials[0][v] == nil { throw .evalError("\(errorVerb) `\(v)`") }
            return [TLAState(partials[0])]
        }
        var out: [TLAState] = []
        var seen: Set<TLAState> = []
        for partial in partials {
            for v in module.variables where partial[v] == nil { throw .evalError("\(errorVerb) `\(v)`") }
            let state = TLAState(partial)
            if seen.insert(state).inserted { out.append(state) }
        }
        return out
    }

    private mutating func enumerateStates(exprID: Int, context: ActionContext) throws(TLAError) -> [[String: TLAValue]]
    {
        var initAssigned: [String: TLAValue] = [:]
        initAssigned.reserveCapacity(module.variables.count)
        var worklist = [ActionBranch(todo: [exprID], assigned: initAssigned, bindings: [:])]
        var completed: [[String: TLAValue]] = []
        while var branch = worklist.popLast() {
            var alive = true
            while alive {
                do {
                    try budget.consumeSteps(operation: "TLAEvaluator.enumerateStates")
                    try budget.checkDepth(worklist.count + branch.todo.count, operation: "TLAEvaluator.enumerateStates")
                } catch { throw .limit(error) }
                guard let nextExprID = branch.todo.popLast() else {
                    completed.append(branch.assigned)
                    break
                }
                alive = try stepAction(nextExprID, branch: &branch, context: context, worklist: &worklist)
            }
        }
        return completed
    }

    private mutating func stepAction(
        _ exprID: Int,
        branch: inout ActionBranch,
        context: ActionContext,
        worklist: inout [ActionBranch]
    ) throws(TLAError) -> Bool {
        guard exprID >= 0, exprID < module.exprs.count else {
            throw .evalError("invalid action expression id \(exprID)")
        }
        switch module.exprs[exprID] {
            case .binary(.and, let lhs, let rhs):
                branch.todo.append(rhs)
                branch.todo.append(lhs)
                return true
            case .binary(.or, let lhs, let rhs):
                var right = branch
                right.todo.append(rhs)
                worklist.append(right)
                branch.todo.append(lhs)
                return true
            case .ident(let name):
                if let def = module.definitions[name], def.parameters.isEmpty {
                    branch.todo.append(def.body)
                    return true
                }
                return try evalBoolGuard(exprID, branch: branch, context: context)
            case .call(let name, let args):
                try stepCall(name: name, args: args, branch: &branch, context: context)
                return true
            case .exists(let variable, let domainID, let bodyID):
                guard
                    case .set(let elements) = try eval(domainID, state: context.currentState, bindings: branch.bindings)
                else {
                    throw .evalError("\\E domain in action must be a set")
                }
                for elem in elements.reversed() {
                    var child = branch
                    child.bindings[variable] = elem
                    child.todo.append(bodyID)
                    worklist.append(child)
                }
                return false
            case .ifThenElse(let condID, let thenID, let elseID):
                guard case .bool(let b) = try eval(condID, state: context.currentState, bindings: branch.bindings)
                else {
                    throw .evalError("IF condition in action must be Bool")
                }
                branch.todo.append(b ? thenID : elseID)
                return true
            case .letIn(let name, let valID, let bodyID):
                branch.bindings[name] = try eval(valID, state: context.currentState, bindings: branch.bindings)
                branch.todo.append(bodyID)
                return true
            case .caseExpr(let arms):
                try stepCaseAction(arms, branch: &branch, context: context)
                return true
            case .unchanged(let vars):
                return try stepUnchanged(vars, branch: &branch, context: context)
            case .binary(.eq, let lhsID, let rhsID):
                return try stepAssignEq(exprID, pair: (lhsID, rhsID), branch: &branch, context: context)
            case .binary(.mem, let lhsID, let rhsID):
                guard let target = assignmentTarget(lhsID, isInit: context.isInit) else {
                    return try evalBoolGuard(exprID, branch: branch, context: context)
                }
                guard case .set(let elements) = try evalInBranch(rhsID, branch, context) else {
                    throw .evalError("`\\in` assignment RHS must evaluate to a set")
                }
                for elem in elements.reversed() where branch.assigned[target] == nil || branch.assigned[target] == elem
                {
                    var child = branch
                    child.assigned[target] = elem
                    worklist.append(child)
                }
                return false
            default:
                return try evalBoolGuard(exprID, branch: branch, context: context)
        }
    }

    private mutating func stepCall(
        name: String,
        args: [Int],
        branch: inout ActionBranch,
        context: ActionContext
    ) throws(TLAError) {
        guard let def = module.definitions[name], def.parameters.count == args.count else {
            throw .evalError("unknown action operator `\(name)`")
        }
        for (param, argID) in zip(def.parameters, args) {
            branch.bindings[param] = try eval(argID, state: context.currentState, bindings: branch.bindings)
        }
        branch.todo.append(def.body)
    }

    private mutating func stepCaseAction(
        _ arms: [TLAExpr.CaseArm],
        branch: inout ActionBranch,
        context: ActionContext
    ) throws(TLAError) {
        for arm in arms {
            if let condID = arm.condition {
                guard case .bool(let ok) = try eval(condID, state: context.currentState, bindings: branch.bindings)
                else {
                    throw .evalError("CASE condition in action must be Bool")
                }
                if !ok { continue }
            }
            branch.todo.append(arm.body)
            return
        }
        throw .evalError("no CASE arm matched in action")
    }

    private func stepUnchanged(
        _ vars: [String],
        branch: inout ActionBranch,
        context: ActionContext
    ) throws(TLAError) -> Bool {
        let targets = vars.allSatisfy { variableSet.contains($0) } ? vars : expandUnchangedVars(vars)
        for v in targets {
            guard let cur = context.currentState[v] else { throw .evalError("UNCHANGED variable `\(v)` missing") }
            if let existing = branch.assigned[v], existing != cur { return false }
            branch.assigned[v] = cur
        }
        return true
    }

    private mutating func stepAssignEq(
        _ exprID: Int,
        pair: (lhs: Int, rhs: Int),
        branch: inout ActionBranch,
        context: ActionContext
    ) throws(TLAError) -> Bool {
        guard let target = assignmentTarget(pair.lhs, isInit: context.isInit) else {
            return try evalBoolGuard(exprID, branch: branch, context: context)
        }
        let val = try evalInBranch(pair.rhs, branch, context)
        if let existing = branch.assigned[target], existing != val { return false }
        branch.assigned[target] = val
        return true
    }

    private mutating func evalInBranch(_ id: Int, _ branch: ActionBranch, _ ctx: ActionContext) throws(TLAError)
        -> TLAValue
    {
        try eval(id, state: ctx.currentState, nextState: branch.assigned, bindings: branch.bindings)
    }

    private func assignmentTarget(_ exprID: Int, isInit: Bool) -> String? {
        switch module.exprs[exprID] {
            case .primed(let name) where !isInit: name
            case .ident(let name) where isInit && variableSet.contains(name): name
            default: nil
        }
    }

    private mutating func evalBoolGuard(_ exprID: Int, branch: ActionBranch, context: ActionContext) throws(TLAError)
        -> Bool
    {
        guard case .bool(let ok) = try evalInBranch(exprID, branch, context) else {
            throw .evalError("guard expression did not evaluate to Bool")
        }
        return ok
    }
}
