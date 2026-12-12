extension PlusCalParser {
    static func handleContainerClose(
        _ state: inout State,
        stack: inout [ContainerFrame]
    ) throws(PlusCalError) -> Bool {
        switch stack[stack.count - 1].kind {
            case .root:
                return false
            case .ifThen(let cond):
                return try closeIfThen(&state, cond: cond, stack: &stack)
            case .ifElse(let cond, let thenBody):
                return closeBlockStmt(&state, expectedEnd: "if", stack: &stack) { body in
                    .ifElse(condition: cond, thenBody: thenBody, elseBody: body)
                }
            case .whileLoop(let cond):
                return closeBlockStmt(&state, expectedEnd: "while", stack: &stack) { body in
                    .whileLoop(condition: cond, body: body)
                }
            case .either(var branches):
                return try closeEither(&state, branches: &branches, stack: &stack)
            case .with(let v, let isSet, let domain):
                return closeBlockStmt(&state, expectedEnd: "with", stack: &stack) { body in
                    .with(variable: v, isSet: isSet, domainExpr: domain, body: body)
                }
        }
    }

    private static func closeIfThen(
        _ state: inout State,
        cond: String,
        stack: inout [ContainerFrame]
    ) throws(PlusCalError) -> Bool {
        let tok = state.current.text
        if state.isCSyntax {
            guard tok == "}" else { return false }
            state.advance()
            stack[stack.count - 1].flushLabel(into: &state)
            let thenBody = stack.removeLast().stmts
            if state.matchText("else") {
                try state.expectText("{")
                stack.append(ContainerFrame(kind: .ifElse(cond: cond, thenBody: thenBody)))
            } else {
                let id = state.addStmt(.ifElse(condition: cond, thenBody: thenBody, elseBody: []))
                stack[stack.count - 1].appendStmt(id)
            }
            return true
        }
        if tok == "else" {
            state.advance()
            stack[stack.count - 1].flushLabel(into: &state)
            let thenBody = stack.removeLast().stmts
            stack.append(ContainerFrame(kind: .ifElse(cond: cond, thenBody: thenBody)))
            return true
        }
        if tok == "end" {
            state.advance()
            _ = state.matchText("if")
            stack[stack.count - 1].flushLabel(into: &state)
            let thenBody = stack.removeLast().stmts
            let id = state.addStmt(.ifElse(condition: cond, thenBody: thenBody, elseBody: []))
            stack[stack.count - 1].appendStmt(id)
            return true
        }
        return false
    }

    private static func closeEither(
        _ state: inout State,
        branches: inout [[Int]],
        stack: inout [ContainerFrame]
    ) throws(PlusCalError) -> Bool {
        let tok = state.current.text
        if state.isCSyntax {
            guard tok == "}" else { return false }
            state.advance()
            stack[stack.count - 1].flushLabel(into: &state)
            branches.append(stack.removeLast().stmts)
            if state.matchText("or") {
                try state.expectText("{")
                stack.append(ContainerFrame(kind: .either(branches: branches)))
            } else {
                let id = state.addStmt(.either(branches: branches))
                stack[stack.count - 1].appendStmt(id)
            }
            return true
        }
        if tok == "or" {
            state.advance()
            stack[stack.count - 1].flushLabel(into: &state)
            branches.append(stack.removeLast().stmts)
            stack.append(ContainerFrame(kind: .either(branches: branches)))
            return true
        }
        if tok == "end" {
            state.advance()
            _ = state.matchText("either")
            stack[stack.count - 1].flushLabel(into: &state)
            branches.append(stack.removeLast().stmts)
            let id = state.addStmt(.either(branches: branches))
            stack[stack.count - 1].appendStmt(id)
            return true
        }
        return false
    }

    private static func closeBlockStmt(
        _ state: inout State,
        expectedEnd: String,
        stack: inout [ContainerFrame],
        build: ([Int]) -> PlusCalStmt
    ) -> Bool {
        let tok = state.current.text
        if state.isCSyntax {
            guard tok == "}" else { return false }
            state.advance()
        } else {
            guard tok == "end" else { return false }
            state.advance()
            _ = state.matchText(expectedEnd)
        }
        stack[stack.count - 1].flushLabel(into: &state)
        let body = stack.removeLast().stmts
        let id = state.addStmt(build(body))
        stack[stack.count - 1].appendStmt(id)
        return true
    }
}
