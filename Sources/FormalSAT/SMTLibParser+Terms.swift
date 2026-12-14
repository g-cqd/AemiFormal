internal import FormalSupport

extension SMTLibParser {
    struct ScriptBuilder {
        var script = SMTScript()
        var internMap: [SMTTerm: Int] = [:]
        var budget: Budget

        mutating func intern(_ term: SMTTerm) throws(SATError) -> Int {
            if let existing = internMap[term] { return existing }
            do { try budget.checkNodes(script.terms.count + 1, operation: "SMTLibParser.intern") } catch {
                throw .limit(error)
            }
            let id = script.terms.count
            script.terms.append(term)
            internMap[term] = id
            return id
        }

        mutating func parseCommand(_ expr: SExpr) throws(SATError) {
            guard case .list(let items) = expr, let first = items.first, case .atom(let cmd) = first else {
                throw .parseError("expected top-level SMT-LIB2 command list")
            }
            switch cmd {
                case "set-logic":
                    guard items.count == 2, let logic = items[1].symbolName else {
                        throw .parseError("invalid set-logic command")
                    }
                    script.commands.append(.setLogic(logic))
                case "declare-const":
                    guard items.count == 3, let name = items[1].symbolName else {
                        throw .parseError("invalid declare-const command")
                    }
                    script.commands.append(.declareConst(name: name, sort: try parseSort(items[2])))
                case "declare-fun":
                    try parseDeclareFun(items)
                case "define-fun":
                    try parseDefineFun(items)
                case "assert":
                    guard items.count == 2 else { throw .parseError("invalid assert command") }
                    script.commands.append(.assert(term: try parseTerm(items[1])))
                case "push":
                    script.commands.append(.push(try parseOptionalCount(items)))
                case "pop":
                    script.commands.append(.pop(try parseOptionalCount(items)))
                case "check-sat":
                    try parseNullaryCommand(cmd, items)
                case "get-model":
                    try parseNullaryCommand(cmd, items)
                case "get-value":
                    guard items.count == 2, case .list(let symItems) = items[1] else {
                        throw .parseError("get-value expects a list of symbols")
                    }
                    var names: [String] = []
                    for sym in symItems {
                        guard let n = sym.symbolName else {
                            throw .parseError("get-value expects symbol names")
                        }
                        names.append(n)
                    }
                    script.commands.append(.getValue(names))
                case "exit", "set-option", "set-info":
                    if cmd == "exit" { try parseNullaryCommand(cmd, items) }
                default:
                    throw .unsupportedOperator("SMT command `\(cmd)`")
            }
        }

        private mutating func parseDeclareFun(_ items: [SExpr]) throws(SATError) {
            guard items.count == 4, let name = items[1].symbolName, case .list(let paramExprs) = items[2] else {
                throw .parseError("invalid declare-fun command")
            }
            let params = try paramExprs.map { p throws(SATError) in try parseSort(p) }
            let resultSort = try parseSort(items[3])
            let cmd: SMTCommand =
                params.isEmpty
                ? .declareConst(name: name, sort: resultSort)
                : .declareFun(name: name, params: params, result: resultSort)
            script.commands.append(cmd)
        }

        private mutating func parseDefineFun(_ items: [SExpr]) throws(SATError) {
            guard items.count == 5, let name = items[1].symbolName, case .list(let paramExprs) = items[2] else {
                throw .parseError("invalid define-fun command")
            }
            let rawPairs = try parseNamedPairs(paramExprs, context: "define-fun parameter")
            let params = try rawPairs.map { pair throws(SATError) in
                SMTCommand.Param(name: pair.0, sort: try parseSort(pair.1))
            }
            let resultSort = try parseSort(items[3])
            let bodyID = try parseTerm(items[4])
            script.commands.append(.defineFun(name: name, params: params, result: resultSort, body: bodyID))
        }

        private func parseOptionalCount(_ items: [SExpr]) throws(SATError) -> Int {
            if items.count == 1 { return 1 }
            guard items.count == 2 else { throw .parseError("invalid push/pop depth") }
            return try parseNonNegativeNumeral(items[1], context: "push/pop depth")
        }

        mutating func parseScalarSort(_ expr: SExpr) throws(SATError) -> SMTSort.ScalarSort {
            switch expr {
                case .atom("Bool"): return .bool
                case .list(let items) where items.count == 3:
                    if case .atom("_") = items[0], case .atom("BitVec") = items[1] {
                        let w = try parseNonNegativeNumeral(items[2], context: "BitVec sort width")
                        try SMTLibParser.checkBitWidth(w, operation: "SMTLibParser.parseScalarSort", budget: &budget)
                        return .bitVec(w)
                    }
                    throw .parseError("unsupported scalar sort")
                default:
                    throw .parseError("unsupported scalar sort")
            }
        }

        mutating func parseSort(_ expr: SExpr) throws(SATError) -> SMTSort {
            if case .list(let items) = expr, items.count == 3, case .atom("Array") = items[0] {
                return .array(index: try parseScalarSort(items[1]), element: try parseScalarSort(items[2]))
            }
            return try parseScalarSort(expr).asSort
        }

        private enum TermFrame {
            case visit(SExpr)
            case buildApply(op: String, indices: [Int], argCount: Int)
            case buildConstArray(index: SMTSort.ScalarSort, element: SMTSort.ScalarSort)
            case buildLet(names: [String])
        }

        mutating func parseTerm(_ root: SExpr) throws(SATError) -> Int {
            var stack: [TermFrame] = [.visit(root)]
            var results: [Int] = []

            while let frame = stack.popLast() {
                do { try budget.consumeSteps(operation: "SMTLibParser.parseTerm") } catch { throw .limit(error) }
                switch frame {
                    case .visit(let node):
                        try pushTermNode(node, stack: &stack, results: &results)
                    case .buildApply(let op, let indices, let argCount):
                        guard argCount <= results.count else { throw .parseError("term stack underflow") }
                        try validateBuiltinArity(op: op, indices: indices, argCount: argCount)
                        let args = Array(results[(results.count - argCount)...])
                        results.removeLast(argCount)
                        results.append(try intern(.apply(op: op, indices: indices, args: args)))
                    case .buildConstArray(let idxSort, let elemSort):
                        guard let valID = results.popLast() else { throw .parseError("term stack underflow") }
                        results.append(try intern(.constArray(index: idxSort, element: elemSort, value: valID)))
                    case .buildLet(let names):
                        let needed = names.count + 1
                        guard needed <= results.count else { throw .parseError("let stack underflow") }
                        let body = results.removeLast()
                        let vals = Array(results[(results.count - names.count)...])
                        results.removeLast(names.count)
                        results.append(try intern(.letExpr(bindings: Array(zip(names, vals)), body: body)))
                }
            }
            guard let id = results.last else { throw .parseError("empty SMT term") }
            return id
        }

        private mutating func pushTermNode(
            _ node: SExpr,
            stack: inout [TermFrame],
            results: inout [Int]
        ) throws(SATError) {
            switch node {
                case .atom(let s):
                    results.append(try parseAtomTerm(s))
                case .quotedSymbol(let s):
                    results.append(try intern(.symbol(s)))
                case .stringLit:
                    throw .parseError("unexpected string literal in SMT term")
                case .list(let items):
                    guard let head = items.first else { throw .parseError("empty list term") }
                    if case .atom("_") = head {
                        results.append(try parseIndexedConstant(items))
                        return
                    }
                    if case .atom("let") = head {
                        try pushLet(items, stack: &stack)
                        return
                    }
                    if let (idxSort, elemSort) = try parseAsConstHead(head) {
                        guard items.count == 2 else {
                            throw .parseError("`as const` requires 1 default value argument")
                        }
                        stack.append(.buildConstArray(index: idxSort, element: elemSort))
                        stack.append(.visit(items[1]))
                        return
                    }
                    guard items.count >= 2 else {
                        throw .parseError("invalid 0-argument function application")
                    }
                    let (op, indices) = try parseOperatorHead(head)
                    stack.append(.buildApply(op: op, indices: indices, argCount: items.count - 1))
                    for arg in items.dropFirst().reversed() { stack.append(.visit(arg)) }
            }
        }

        private func pushLet(_ items: [SExpr], stack: inout [TermFrame]) throws(SATError) {
            guard items.count == 3, case .list(let bindList) = items[1] else {
                throw .parseError("invalid let expression")
            }
            let pairs = try parseNamedPairs(bindList, context: "let binding")
            stack.append(.buildLet(names: pairs.map(\.0)))
            stack.append(.visit(items[2]))
            for (_, v) in pairs.reversed() { stack.append(.visit(v)) }
        }

        var didExit = false
    }
}
