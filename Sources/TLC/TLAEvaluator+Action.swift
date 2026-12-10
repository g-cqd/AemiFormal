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
        var out: [TLAState] = []
        var seen: Set<TLAState> = []
        for partial in partials {
            for variable in module.variables where partial[variable] == nil {
                throw .evalError("\(errorVerb) `\(variable)`")
            }
            let state = TLAState(partial)
            if seen.insert(state).inserted { out.append(state) }
        }
        return out
    }

    private mutating func enumerateStates(exprID: Int, context: ActionContext) throws(TLAError) -> [[String: TLAValue]]
    {
        var worklist = [ActionBranch(todo: [exprID], assigned: [:], bindings: [:])]
        var completed: [[String: TLAValue]] = []
        while var branch = worklist.popLast() {
            do {
                try budget.consumeSteps(operation: "TLAEvaluator.enumerateStates")
                try budget.checkDepth(worklist.count + branch.todo.count, operation: "TLAEvaluator.enumerateStates")
            } catch { throw .limit(error) }
            guard let nextExprID = branch.todo.popLast() else {
                completed.append(branch.assigned)
                continue
            }
            try stepAction(nextExprID, branch: &branch, context: context, worklist: &worklist)
        }
        return completed
    }

    private mutating func stepAction(
        _ exprID: Int,
        branch: inout ActionBranch,
        context: ActionContext,
        worklist: inout [ActionBranch]
    ) throws(TLAError) {
        guard exprID >= 0, exprID < module.exprs.count else {
            throw .evalError("invalid action expression id \(exprID)")
        }
        switch module.exprs[exprID] {
            case .binary(.and, let lhs, let rhs):
                branch.todo.append(rhs)
                branch.todo.append(lhs)
                worklist.append(branch)
            case .binary(.or, let lhs, let rhs):
                var right = branch
                right.todo.append(rhs)
                worklist.append(right)
                branch.todo.append(lhs)
                worklist.append(branch)
            case .ident(let name):
                if let def = module.definitions[name], def.parameters.isEmpty {
                    branch.todo.append(def.body)
                    worklist.append(branch)
                } else if try evalBoolGuard(exprID, branch: branch, context: context) {
                    worklist.append(branch)
                }
            case .call(let name, let args):
                try stepCall(name: name, args: args, branch: &branch, context: context, worklist: &worklist)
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
            case .ifThenElse(let condID, let thenID, let elseID):
                guard case .bool(let b) = try eval(condID, state: context.currentState, bindings: branch.bindings)
                else {
                    throw .evalError("IF condition in action must be Bool")
                }
                branch.todo.append(b ? thenID : elseID)
                worklist.append(branch)
            case .letIn(let name, let valID, let bodyID):
                branch.bindings[name] = try eval(valID, state: context.currentState, bindings: branch.bindings)
                branch.todo.append(bodyID)
                worklist.append(branch)
            case .caseExpr(let arms):
                try stepCaseAction(arms, branch: &branch, context: context, worklist: &worklist)
            case .unchanged(let vars):
                try stepUnchanged(expandUnchangedVars(vars), branch: &branch, context: context, worklist: &worklist)
            case .binary(.eq, let lhsID, let rhsID):
                try stepAssignEq(exprID, pair: (lhsID, rhsID), branch: &branch, context: context, worklist: &worklist)
            case .binary(.mem, let lhsID, let rhsID):
                try stepAssignMem(exprID, pair: (lhsID, rhsID), branch: branch, context: context, worklist: &worklist)
            default:
                if try evalBoolGuard(exprID, branch: branch, context: context) { worklist.append(branch) }
        }
    }

    private mutating func stepCall(
        name: String,
        args: [Int],
        branch: inout ActionBranch,
        context: ActionContext,
        worklist: inout [ActionBranch]
    ) throws(TLAError) {
        guard let def = module.definitions[name], def.parameters.count == args.count else {
            throw .evalError("unknown action operator `\(name)`")
        }
        for (param, argID) in zip(def.parameters, args) {
            branch.bindings[param] = try eval(argID, state: context.currentState, bindings: branch.bindings)
        }
        branch.todo.append(def.body)
        worklist.append(branch)
    }

    private mutating func stepCaseAction(
        _ arms: [TLAExpr.CaseArm],
        branch: inout ActionBranch,
        context: ActionContext,
        worklist: inout [ActionBranch]
    ) throws(TLAError) {
        for arm in arms {
            guard let condID = arm.condition else {
                branch.todo.append(arm.body)
                worklist.append(branch)
                return
            }
            guard case .bool(let ok) = try eval(condID, state: context.currentState, bindings: branch.bindings) else {
                throw .evalError("CASE condition in action must be Bool")
            }
            if ok {
                branch.todo.append(arm.body)
                worklist.append(branch)
                return
            }
        }
        throw .evalError("no CASE arm matched in action")
    }

    private func stepUnchanged(
        _ vars: [String],
        branch: inout ActionBranch,
        context: ActionContext,
        worklist: inout [ActionBranch]
    ) throws(TLAError) {
        for variable in vars {
            guard let curVal = context.currentState[variable] else {
                throw .evalError("UNCHANGED variable `\(variable)` missing")
            }
            if let existing = branch.assigned[variable], existing != curVal { return }
            branch.assigned[variable] = curVal
        }
        worklist.append(branch)
    }

    private mutating func stepAssignEq(
        _ exprID: Int,
        pair: (lhs: Int, rhs: Int),
        branch: inout ActionBranch,
        context: ActionContext,
        worklist: inout [ActionBranch]
    ) throws(TLAError) {
        if let target = assignmentTarget(pair.lhs, isInit: context.isInit) {
            let val = try eval(
                pair.rhs,
                state: context.currentState,
                nextState: branch.assigned,
                bindings: branch.bindings
            )
            if let existing = branch.assigned[target], existing != val { return }
            branch.assigned[target] = val
            worklist.append(branch)
        } else if try evalBoolGuard(exprID, branch: branch, context: context) {
            worklist.append(branch)
        }
    }

    private mutating func stepAssignMem(
        _ exprID: Int,
        pair: (lhs: Int, rhs: Int),
        branch: ActionBranch,
        context: ActionContext,
        worklist: inout [ActionBranch]
    ) throws(TLAError) {
        if let target = assignmentTarget(pair.lhs, isInit: context.isInit) {
            guard
                case .set(let elements) = try eval(
                    pair.rhs,
                    state: context.currentState,
                    nextState: branch.assigned,
                    bindings: branch.bindings
                )
            else {
                throw .evalError("`\\in` assignment RHS must evaluate to a set")
            }
            for elem in elements.reversed() {
                if let existing = branch.assigned[target], existing != elem { continue }
                var child = branch
                child.assigned[target] = elem
                worklist.append(child)
            }
        } else if try evalBoolGuard(exprID, branch: branch, context: context) {
            worklist.append(branch)
        }
    }

    private func assignmentTarget(_ exprID: Int, isInit: Bool) -> String? {
        switch module.exprs[exprID] {
            case .primed(let name) where !isInit: name
            case .ident(let name) where isInit && module.variables.contains(name): name
            default: nil
        }
    }

    private mutating func evalBoolGuard(_ exprID: Int, branch: ActionBranch, context: ActionContext) throws(TLAError)
        -> Bool
    {
        guard
            case .bool(let ok) = try eval(
                exprID,
                state: context.currentState,
                nextState: branch.assigned,
                bindings: branch.bindings
            )
        else {
            throw .evalError("guard expression did not evaluate to Bool")
        }
        return ok
    }
}
