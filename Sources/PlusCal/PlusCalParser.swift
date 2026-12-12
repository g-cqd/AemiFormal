public import FormalSupport

/// Iterative (non-recursive) PlusCal parser supporting both C-syntax and P-syntax (ADR-0003).
public enum PlusCalParser {
    struct State {
        let tokens: [PlusCalToken]
        var pos = 0
        var isCSyntax = false
        var stmts: [PlusCalStmt] = []

        var current: PlusCalToken {
            pos < tokens.count ? tokens[pos] : PlusCalToken(kind: .eof, text: "", offset: 0)
        }

        func peek(_ offset: Int) -> PlusCalToken {
            let idx = pos + offset
            return idx < tokens.count ? tokens[idx] : PlusCalToken(kind: .eof, text: "", offset: 0)
        }

        @discardableResult
        mutating func advance() -> PlusCalToken {
            let tok = current
            if pos < tokens.count { pos += 1 }
            return tok
        }

        mutating func matchText(_ text: String) -> Bool {
            if current.text == text {
                advance()
                return true
            }
            return false
        }

        mutating func expectText(_ text: String) throws(PlusCalError) {
            guard matchText(text) else {
                throw .syntaxError("expected `\(text)` near `\(current.text)`")
            }
        }

        mutating func expectIdent() throws(PlusCalError) -> String {
            guard case .ident(let name) = current.kind else {
                throw .syntaxError("expected identifier near `\(current.text)`")
            }
            advance()
            return name
        }

        mutating func addStmt(_ stmt: PlusCalStmt) -> Int {
            let id = stmts.count
            stmts.append(stmt)
            return id
        }
    }

    public static func parse(_ source: String, budget: inout Budget) throws(PlusCalError) -> PlusCalProgram {
        let block = try PlusCalLexer.extractAlgorithmBlock(source)
        let tokens = try PlusCalLexer.tokenize(block.body, budget: &budget)
        var state = State(tokens: tokens)

        try state.expectText("--")
        let isFair = state.matchText("fair")
        try state.expectText("algorithm")
        let algName = try state.expectIdent()
        state.isCSyntax = state.matchText("{")

        var globals: [PlusCalProgram.VarDecl] = []
        if state.current.text == "variables" || state.current.text == "variable" {
            globals = try parseVarDecls(&state, budget: &budget)
        }

        var processes: [PlusCalProgram.ProcessDecl] = []
        var singleBody: [Int] = []

        if state.current.text == "fair" || state.current.text == "process" {
            while state.current.text == "fair" || state.current.text == "process" {
                do { try budget.consumeSteps(operation: "pluscal.parseProcess") } catch { throw .limitExceeded(error) }
                processes.append(try parseProcess(&state, budget: &budget))
            }
        } else {
            if state.isCSyntax {
                try state.expectText("{")
                singleBody = try parseBlock(&state, stopKeywords: ["}"], budget: &budget)
                try state.expectText("}")
            } else {
                try state.expectText("begin")
                singleBody = try parseBlock(&state, stopKeywords: ["end"], budget: &budget)
                try state.expectText("end")
                _ = state.matchText("algorithm")
                _ = state.matchText(";")
            }
        }

        if state.isCSyntax {
            _ = state.matchText("}")
        }

        return PlusCalProgram(
            name: algName,
            isFair: isFair,
            isCSyntax: state.isCSyntax,
            globals: globals,
            singleBody: singleBody,
            processes: processes,
            stmts: state.stmts,
            outerModuleName: block.outerModuleName,
            outerPrefix: block.outerPrefix,
            outerSuffix: block.outerSuffix
        )
    }

    static func parseVarDecls(
        _ state: inout State,
        budget: inout Budget
    ) throws(PlusCalError) -> [PlusCalProgram.VarDecl] {
        _ = state.advance()  // variables / variable
        var decls: [PlusCalProgram.VarDecl] = []
        while state.current.kind != .eof {
            do { try budget.consumeSteps(operation: "pluscal.parseVars") } catch { throw .limitExceeded(error) }
            let t = state.current.text
            if t == "{" || t == "begin" || t == "process" || t == "fair" || t == ";" {
                if t == ";" { state.advance() }
                break
            }
            let name = try state.expectIdent()
            let isSet: Bool
            if state.matchText("=") {
                isSet = false
            } else if state.matchText("\\in") {
                isSet = true
            } else {
                isSet = false
                decls.append(PlusCalProgram.VarDecl(name: name, isSetMembership: false, initExpr: "0"))
                _ = state.matchText(",") || state.matchText(";")
                continue
            }
            let expr = try readExprUntil(&state, stops: [",", ";", "{", "begin", "process", "fair"], budget: &budget)
            decls.append(PlusCalProgram.VarDecl(name: name, isSetMembership: isSet, initExpr: expr))
            if state.matchText(";") {
                let next = state.current.text
                if next == "{" || next == "begin" || next == "process" || next == "fair" || next == "}" {
                    break
                }
            } else {
                _ = state.matchText(",")
            }
        }
        return decls
    }

    private static func parseProcess(
        _ state: inout State,
        budget: inout Budget
    ) throws(PlusCalError) -> PlusCalProgram.ProcessDecl {
        let isFair = state.matchText("fair")
        _ = state.matchText("+")
        try state.expectText("process")
        let hasParen = state.matchText("(")
        let name = try state.expectIdent()
        let isSet: Bool
        if state.matchText("\\in") {
            isSet = true
        } else {
            try state.expectText("=")
            isSet = false
        }
        let idExpr = try readExprUntil(
            &state,
            stops: hasParen ? [")"] : ["variables", "variable", "{", "begin"],
            budget: &budget
        )
        if hasParen { try state.expectText(")") }

        var locals: [PlusCalProgram.VarDecl] = []
        if state.current.text == "variables" || state.current.text == "variable" {
            locals = try parseVarDecls(&state, budget: &budget)
        }

        let body: [Int]
        if state.isCSyntax {
            try state.expectText("{")
            body = try parseBlock(&state, stopKeywords: ["}"], budget: &budget)
            try state.expectText("}")
        } else {
            try state.expectText("begin")
            body = try parseBlock(&state, stopKeywords: ["end"], budget: &budget)
            try state.expectText("end")
            _ = state.matchText("process")
            _ = state.matchText(";")
        }
        return PlusCalProgram.ProcessDecl(
            name: name,
            isFair: isFair,
            isSet: isSet,
            idExpr: idExpr,
            locals: locals,
            body: body
        )
    }

    static func readExprUntil(
        _ state: inout State,
        stops: Set<String>,
        budget: inout Budget
    ) throws(PlusCalError) -> String {
        var parts: [String] = []
        var paren = 0
        var bracket = 0
        var brace = 0
        while state.current.kind != .eof {
            do { try budget.consumeSteps(operation: "pluscal.readExpr") } catch { throw .limitExceeded(error) }
            let text = state.current.text
            if paren == 0 && bracket == 0 && brace == 0 && stops.contains(text) { break }
            if text == "(" || text == "<<" { paren += 1 }
            if text == ")" || text == ">>" {
                if paren == 0 && stops.contains(text) { break }
                paren = max(0, paren - 1)
            }
            if text == "[" { bracket += 1 }
            if text == "]" { bracket = max(0, bracket - 1) }
            if text == "{" { brace += 1 }
            if text == "}" {
                if brace == 0 && stops.contains(text) { break }
                brace = max(0, brace - 1)
            }
            parts.append(text)
            state.advance()
        }
        return parts.joined(separator: " ")
    }
}
