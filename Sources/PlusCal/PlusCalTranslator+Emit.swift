internal import FormalSupport

extension PlusCalTranslator {
    static func emitModuleBody(
        state: LoweringState,
        startLabels: [String: String],
        budget: inout Budget
    ) throws(PlusCalError) -> String {
        var lines: [String] = []
        lines.append("VARIABLES " + state.allVarNames.joined(separator: ", "))
        lines.append("vars == << " + state.allVarNames.joined(separator: ", ") + " >>")

        if state.isMultiProcess {
            let procSets = state.program.processes.map { $0.isSet ? "(\($0.idExpr))" : "{\($0.idExpr)}" }
            lines.append("ProcSet == " + procSets.joined(separator: " \\cup "))
        }
        lines.append(emitInit(state: state, startLabels: startLabels))

        for block in state.blocks {
            do { try budget.consumeSteps(operation: "pluscal.emit") } catch { throw .limitExceeded(error) }
            lines.append(try emitAction(block: block, state: state, budget: &budget))
        }
        lines.append(contentsOf: emitNextAndSpec(state: state))
        return lines.joined(separator: "\n\n")
    }

    private static func emitNextAndSpec(state: LoweringState) -> [String] {
        var lines: [String] = []
        if state.isMultiProcess {
            lines.append(
                "Terminating == /\\ \\A self \\in ProcSet : pc[self] = \"Done\"\n               /\\ UNCHANGED vars"
            )
            for proc in state.program.processes {
                let procBlocks = state.blocks.filter { $0.processName == proc.name }
                let disj = procBlocks.map { "\($0.name)(self)" }.joined(separator: " \\/ ")
                lines.append("\(proc.name)(self) == \(disj.isEmpty ? "FALSE" : disj)")
            }
            let procSteps = state.program.processes.map { p in
                let domain = p.isSet ? p.idExpr : "{\(p.idExpr)}"
                return "(\\E self \\in \(domain) : \(p.name)(self))"
            }
            lines.append("Next == " + (procSteps + ["Terminating"]).joined(separator: " \\/ "))
        } else {
            lines.append("Terminating == pc = \"Done\" /\\ UNCHANGED vars")
            let disj = (state.blocks.map(\.name) + ["Terminating"]).joined(separator: " \\/ ")
            lines.append("Next == \(disj)")
        }
        lines.append(
            state.program.isFair
                ? "Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)"
                : "Spec == Init /\\ [][Next]_vars"
        )
        return lines
    }

    private static func emitInit(state: LoweringState, startLabels: [String: String]) -> String {
        var clauses: [String] = []
        for g in state.program.globals {
            clauses.append(g.isSetMembership ? "\(g.name) \\in \(g.initExpr)" : "\(g.name) = \(g.initExpr)")
        }
        for proc in state.program.processes {
            let domain = proc.isSet ? proc.idExpr : "{\(proc.idExpr)}"
            for loc in proc.locals {
                let rhs =
                    loc.isSetMembership
                    ? "[\(domain) -> \(loc.initExpr)]"
                    : "[self \\in \(domain) |-> \(loc.initExpr)]"
                clauses.append(loc.isSetMembership ? "\(loc.name) \\in \(rhs)" : "\(loc.name) = \(rhs)")
            }
        }
        if state.isMultiProcess {
            let pcCases = state.program.processes.map { proc in
                let domain = proc.isSet ? proc.idExpr : "{\(proc.idExpr)}"
                let start = startLabels[proc.name] ?? "Done"
                return "self \\in \(domain) -> \"\(start)\""
            }
            clauses.append("pc = [self \\in ProcSet |-> CASE " + pcCases.joined(separator: " [] ") + "]")
        } else {
            clauses.append("pc = \"\(startLabels["_single"] ?? "Done")\"")
        }
        return "Init ==\n    /\\ " + clauses.joined(separator: "\n    /\\ ")
    }

    private static func emitAction(
        block: LabelBlock,
        state: LoweringState,
        budget: inout Budget
    ) throws(PlusCalError) -> String {
        let header = state.isMultiProcess ? "\(block.name)(self) ==" : "\(block.name) =="
        let pcGuard = state.isMultiProcess ? "pc[self] = \"\(block.name)\"" : "pc = \"\(block.name)\""

        if block.stmts.count == 1, case .whileLoop = state.program.stmts[block.stmts[0]] {
            let parts = block.fallthroughLabel.split(separator: "|", maxSplits: 2).map(String.init)
            guard parts.count == 3 else { throw .syntaxError("malformed lowered while loop") }
            let pcTrue = pcAssign(target: parts[0], isMulti: state.isMultiProcess)
            let pcFalse = pcAssign(target: parts[1], isMulti: state.isMultiProcess)
            let unchanged = unchangedClause(assigned: ["pc"], allVars: state.allVarNames)
            return """
                \(header)
                    /\\ \(pcGuard)
                    /\\ IF \(parts[2])
                       THEN \(pcTrue)
                       ELSE \(pcFalse)\(unchanged)
                """
        }

        let bodyExpr = try emitStmtList(
            block.stmts,
            nextLabel: block.fallthroughLabel,
            state: state,
            budget: &budget
        )
        return "\(header)\n    /\\ \(pcGuard)\n    /\\ (\(bodyExpr))"
    }

    static func pcAssign(target: String, isMulti: Bool) -> String {
        isMulti ? "pc' = [pc EXCEPT ![self] = \"\(target)\"]" : "pc' = \"\(target)\""
    }

    private static func unchangedClause(assigned: Set<String>, allVars: [String]) -> String {
        let rest = allVars.filter { !assigned.contains($0) }
        return rest.isEmpty ? "" : "\n    /\\ UNCHANGED << " + rest.joined(separator: ", ") + " >>"
    }
}
