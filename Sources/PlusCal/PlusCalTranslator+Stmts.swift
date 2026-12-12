internal import FormalSupport

extension PlusCalTranslator {
    private struct EmitTask {
        let stmts: [Int]
        let index: Int
        let assigned: Set<String>
        let clauses: [String]
        let wrappers: [String]
        let gotoLabel: String?

        func advance(
            to nextIndex: Int,
            addedClauses: [String] = [],
            addedAssigned: Set<String> = [],
            addedWrappers: [String] = [],
            goto: String? = nil
        ) -> EmitTask {
            EmitTask(
                stmts: stmts,
                index: nextIndex,
                assigned: assigned.union(addedAssigned),
                clauses: clauses + addedClauses,
                wrappers: wrappers + addedWrappers,
                gotoLabel: goto ?? gotoLabel
            )
        }

        func replace(
            stmts newStmts: [Int],
            addedClauses: [String] = [],
            addedWrappers: [String] = []
        ) -> EmitTask {
            EmitTask(
                stmts: newStmts,
                index: 0,
                assigned: assigned,
                clauses: clauses + addedClauses,
                wrappers: wrappers + addedWrappers,
                gotoLabel: gotoLabel
            )
        }
    }

    static func emitStmtList(
        _ stmts: [Int],
        nextLabel: String,
        state: LoweringState,
        budget: inout Budget
    ) throws(PlusCalError) -> String {
        var work: [EmitTask] = [
            EmitTask(stmts: stmts, index: 0, assigned: [], clauses: [], wrappers: [], gotoLabel: nil)
        ]
        var paths: [String] = []

        while let task = work.popLast() {
            do { try budget.consumeSteps(operation: "pluscal.emitPath") } catch { throw .limitExceeded(error) }
            if task.index >= task.stmts.count {
                paths.append(finishPath(task: task, nextLabel: nextLabel, state: state))
                continue
            }
            try stepEmitTask(task, state: state, work: &work)
        }
        return paths.isEmpty ? "TRUE" : paths.joined(separator: " \\/ ")
    }

    private static func finishPath(task: EmitTask, nextLabel: String, state: LoweringState) -> String {
        var parts = task.clauses
        parts.append(pcAssign(target: task.gotoLabel ?? nextLabel, isMulti: state.isMultiProcess))
        var allAssigned = task.assigned
        allAssigned.insert("pc")
        let unchangedVars = state.allVarNames.filter { !allAssigned.contains($0) }
        if !unchangedVars.isEmpty {
            parts.append("UNCHANGED << " + unchangedVars.joined(separator: ", ") + " >>")
        }
        var expr = "(" + parts.joined(separator: " /\\ ") + ")"
        for wrapper in task.wrappers.reversed() {
            expr = "(\(wrapper)\(expr))"
        }
        return expr
    }

    private static func stepEmitTask(
        _ task: EmitTask,
        state: LoweringState,
        work: inout [EmitTask]
    ) throws(PlusCalError) {
        let stmt = state.program.stmts[task.stmts[task.index]]
        let nextIdx = task.index + 1
        switch stmt {
            case .skip:
                work.append(task.advance(to: nextIdx))
            case .await(let expr):
                work.append(task.advance(to: nextIdx, addedClauses: ["(\(expr))"]))
            case .assert(let expr):
                let clause = "Assert(\(expr), \"PlusCal assertion failed\")"
                work.append(task.advance(to: nextIdx, addedClauses: [clause]))
            case .goto(let target):
                work.append(task.advance(to: task.stmts.count, goto: target))
            case .assign(let assigns):
                let (assigned, clauses) = formatAssigns(assigns, state: state)
                work.append(task.advance(to: nextIdx, addedClauses: clauses, addedAssigned: assigned))
            case .ifElse(let cond, let thenBody, let elseBody):
                let tail = Array(task.stmts[nextIdx...])
                work.append(task.replace(stmts: elseBody + tail, addedClauses: ["~(\(cond))"]))
                work.append(task.replace(stmts: thenBody + tail, addedClauses: ["(\(cond))"]))
            case .either(let branches):
                let tail = Array(task.stmts[nextIdx...])
                for branch in branches.reversed() {
                    work.append(task.replace(stmts: branch + tail))
                }
            case .with(let v, let isSet, let domain, let body):
                let wrapper = isSet ? "\\E \(v) \\in \(domain) : " : "LET \(v) == \(domain) IN "
                work.append(task.replace(stmts: body + Array(task.stmts[nextIdx...]), addedWrappers: [wrapper]))
            case .label(_, let inner):
                work.append(task.replace(stmts: inner + Array(task.stmts[nextIdx...])))
            case .whileLoop:
                throw .syntaxError("nested unlabeled while loop requires a label")
        }
    }

    private static func formatAssigns(
        _ assigns: [PlusCalProgram.Assignment],
        state: LoweringState
    ) -> (Set<String>, [String]) {
        var assigned: Set<String> = []
        var clauses: [String] = []
        for a in assigns {
            assigned.insert(a.target)
            if let idx = a.indexExpr {
                clauses.append("\(a.target)' = [\(a.target) EXCEPT ![\(idx)] = \(a.valueExpr)]")
            } else if state.localVarOwners[a.target] != nil {
                clauses.append("\(a.target)' = [\(a.target) EXCEPT ![self] = \(a.valueExpr)]")
            } else {
                clauses.append("\(a.target)' = (\(a.valueExpr))")
            }
        }
        return (assigned, clauses)
    }
}
