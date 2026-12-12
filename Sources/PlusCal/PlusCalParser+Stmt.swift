internal import FormalSupport

extension PlusCalParser {
    enum ContainerKind {
        case root(stops: Set<String>)
        case ifThen(cond: String)
        case ifElse(cond: String, thenBody: [Int])
        case whileLoop(cond: String)
        case either(branches: [[Int]])
        case with(variable: String, isSet: Bool, domain: String)
    }

    struct ContainerFrame {
        var kind: ContainerKind
        var stmts: [Int] = []
        var activeLabel: String?
        var labelStmts: [Int] = []

        mutating func flushLabel(into state: inout State) {
            if let lbl = activeLabel {
                stmts.append(state.addStmt(.label(name: lbl, body: labelStmts)))
                activeLabel = nil
                labelStmts = []
            }
        }

        mutating func appendStmt(_ id: Int) {
            if activeLabel != nil {
                labelStmts.append(id)
            } else {
                stmts.append(id)
            }
        }
    }

    static func parseBlock(
        _ state: inout State,
        stopKeywords: Set<String>,
        budget: inout Budget
    ) throws(PlusCalError) -> [Int] {
        var stack: [ContainerFrame] = [ContainerFrame(kind: .root(stops: stopKeywords))]
        while !stack.isEmpty {
            do { try budget.consumeSteps(operation: "pluscal.parseStmt") } catch { throw .limitExceeded(error) }
            if state.matchText(";") { continue }
            if case .root(let stops) = stack[stack.count - 1].kind,
                stops.contains(state.current.text) || state.current.kind == .eof
            {
                stack[stack.count - 1].flushLabel(into: &state)
                return stack.removeLast().stmts
            }
            if try handleContainerClose(&state, stack: &stack) { continue }
            if state.current.kind == .eof { break }

            if case .ident(let lbl) = state.current.kind, state.peek(1).text == ":" {
                state.advance()
                state.advance()
                stack[stack.count - 1].flushLabel(into: &state)
                stack[stack.count - 1].activeLabel = lbl
                continue
            }

            try parseNextStatement(&state, stack: &stack, budget: &budget)
        }
        return []
    }

    private static func parseNextStatement(
        _ state: inout State,
        stack: inout [ContainerFrame],
        budget: inout Budget
    ) throws(PlusCalError) {
        switch state.current.text {
            case "skip":
                state.advance()
                stack[stack.count - 1].appendStmt(state.addStmt(.skip))
            case "await", "when":
                state.advance()
                let expr = try readExprUntil(&state, stops: [";", "}", "end", "else", "or"], budget: &budget)
                stack[stack.count - 1].appendStmt(state.addStmt(.await(expr: expr)))
            case "assert":
                state.advance()
                let expr = try readExprUntil(&state, stops: [";", "}", "end", "else", "or"], budget: &budget)
                stack[stack.count - 1].appendStmt(state.addStmt(.assert(expr: expr)))
            case "goto":
                state.advance()
                let target = try state.expectIdent()
                stack[stack.count - 1].appendStmt(state.addStmt(.goto(label: target)))
            case "if":
                state.advance()
                let cond = try readCondition(&state, pStop: "then", budget: &budget)
                stack.append(ContainerFrame(kind: .ifThen(cond: cond)))
            case "while":
                state.advance()
                let cond = try readCondition(&state, pStop: "do", budget: &budget)
                stack.append(ContainerFrame(kind: .whileLoop(cond: cond)))
            case "either":
                state.advance()
                if state.isCSyntax { try state.expectText("{") }
                stack.append(ContainerFrame(kind: .either(branches: [])))
            case "with":
                try openWith(&state, stack: &stack, budget: &budget)
            default:
                let assigns = try parseAssignments(&state, budget: &budget)
                stack[stack.count - 1].appendStmt(state.addStmt(.assign(assigns)))
        }
    }

    private static func readCondition(
        _ state: inout State,
        pStop: String,
        budget: inout Budget
    ) throws(PlusCalError) -> String {
        if state.isCSyntax {
            try state.expectText("(")
            let cond = try readExprUntil(&state, stops: [")"], budget: &budget)
            try state.expectText(")")
            try state.expectText("{")
            return cond
        }
        let cond = try readExprUntil(&state, stops: [pStop], budget: &budget)
        try state.expectText(pStop)
        return cond
    }

    private static func openWith(
        _ state: inout State,
        stack: inout [ContainerFrame],
        budget: inout Budget
    ) throws(PlusCalError) {
        state.advance()
        let hasParen = state.matchText("(")
        let variable = try state.expectIdent()
        let isSet: Bool
        if state.matchText("\\in") {
            isSet = true
        } else {
            try state.expectText("=")
            isSet = false
        }
        let domain = try readExprUntil(&state, stops: hasParen ? [")"] : ["do"], budget: &budget)
        if hasParen { try state.expectText(")") }
        if state.isCSyntax { try state.expectText("{") } else { try state.expectText("do") }
        stack.append(ContainerFrame(kind: .with(variable: variable, isSet: isSet, domain: domain)))
    }

    private static func parseAssignments(
        _ state: inout State,
        budget: inout Budget
    ) throws(PlusCalError) -> [PlusCalProgram.Assignment] {
        var list: [PlusCalProgram.Assignment] = []
        repeat {
            let target = try state.expectIdent()
            var indexExpr: String?
            if state.matchText("[") {
                indexExpr = try readExprUntil(&state, stops: ["]"], budget: &budget)
                try state.expectText("]")
            }
            try state.expectText(":=")
            let val = try readExprUntil(&state, stops: [";", "||", "}", "end", "else", "or"], budget: &budget)
            list.append(PlusCalProgram.Assignment(target: target, indexExpr: indexExpr, valueExpr: val))
        } while state.matchText("||")
        return list
    }
}
