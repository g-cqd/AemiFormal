internal import FormalSupport

extension SMTLibParser {
    struct ScriptBuilder {
        let arena: SExprArena
        var script = SMTScript()
        var internMap: [SMTTerm: Int] = [:]
        var budget: Budget
        var didExit = false

        init(arena: SExprArena, budget: Budget) {
            self.arena = arena
            self.budget = budget
        }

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

        mutating func parseCommand(_ exprID: Int) throws(SATError) {
            guard let slice = arena.listSlice(exprID), let first = slice.first,
                case .atom(let cmd) = arena.nodes[first]
            else {
                throw .parseError("expected top-level SMT-LIB2 command list")
            }
            let items = Array(slice)
            switch cmd {
                case "set-logic":
                    guard items.count == 2, let logic = arena.symbolName(items[1]) else {
                        throw .parseError("invalid set-logic command")
                    }
                    script.commands.append(.setLogic(logic))
                case "declare-const":
                    guard items.count == 3, let name = arena.symbolName(items[1]) else {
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
                    guard items.count == 2, let symItems = arena.listSlice(items[1]) else {
                        throw .parseError("get-value expects a list of symbols")
                    }
                    var names: [String] = []
                    for symID in symItems {
                        guard let n = arena.symbolName(symID) else {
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

        private mutating func parseDeclareFun(_ items: [Int]) throws(SATError) {
            guard items.count == 4, let name = arena.symbolName(items[1]),
                let paramExprs = arena.listSlice(items[2])
            else {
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

        private mutating func parseDefineFun(_ items: [Int]) throws(SATError) {
            guard items.count == 5, let name = arena.symbolName(items[1]),
                let paramExprs = arena.listSlice(items[2])
            else {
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

        private func parseOptionalCount(_ items: [Int]) throws(SATError) -> Int {
            if items.count == 1 { return 1 }
            guard items.count == 2 else { throw .parseError("invalid push/pop depth") }
            return try parseNonNegativeNumeral(items[1], context: "push/pop depth")
        }

        mutating func parseScalarSort(_ exprID: Int) throws(SATError) -> SMTSort.ScalarSort {
            switch arena.nodes[exprID] {
                case .atom("Bool"): return .bool
                case .list(let start, let count) where count == 3:
                    let i0 = arena.children[start]
                    let i1 = arena.children[start + 1]
                    let i2 = arena.children[start + 2]
                    if case .atom("_") = arena.nodes[i0], case .atom("BitVec") = arena.nodes[i1] {
                        let w = try parseNonNegativeNumeral(i2, context: "BitVec sort width")
                        try SMTLibParser.checkBitWidth(w, operation: "SMTLibParser.parseScalarSort", budget: &budget)
                        return .bitVec(w)
                    }
                    throw .parseError("unsupported scalar sort")
                default:
                    throw .parseError("unsupported scalar sort")
            }
        }

        mutating func parseSort(_ exprID: Int) throws(SATError) -> SMTSort {
            if let slice = arena.listSlice(exprID), slice.count == 3 {
                let items = Array(slice)
                if case .atom("Array") = arena.nodes[items[0]] {
                    return .array(index: try parseScalarSort(items[1]), element: try parseScalarSort(items[2]))
                }
            }
            return try parseScalarSort(exprID).asSort
        }

        private enum TermFrame {
            case visit(Int)
            case buildApply(op: String, indices: [Int], argCount: Int)
            case buildConstArray(index: SMTSort.ScalarSort, element: SMTSort.ScalarSort)
            case buildLet(names: [String])
        }

        mutating func parseTerm(_ rootID: Int) throws(SATError) -> Int {
            var stack: [TermFrame] = [.visit(rootID)]
            var results: [Int] = []

            while let frame = stack.popLast() {
                do { try budget.consumeSteps(operation: "SMTLibParser.parseTerm") } catch { throw .limit(error) }
                switch frame {
                    case .visit(let nodeID):
                        try pushTermNode(nodeID, stack: &stack, results: &results)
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
            _ nodeID: Int,
            stack: inout [TermFrame],
            results: inout [Int]
        ) throws(SATError) {
            switch arena.nodes[nodeID] {
                case .atom(let s):
                    results.append(try parseAtomTerm(s))
                case .quotedSymbol(let s):
                    results.append(try intern(.symbol(s)))
                case .stringLit:
                    throw .parseError("unexpected string literal in SMT term")
                case .list(let start, let count):
                    guard count > 0 else { throw .parseError("empty list term") }
                    let headID = arena.children[start]
                    let items = Array(arena.children[start ..< (start + count)])
                    if case .atom("_") = arena.nodes[headID] {
                        results.append(try parseIndexedConstant(items))
                        return
                    }
                    if case .atom("let") = arena.nodes[headID] {
                        try pushLet(items, stack: &stack)
                        return
                    }
                    if let (idxSort, elemSort) = try parseAsConstHead(headID) {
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
                    let (op, indices) = try parseOperatorHead(headID)
                    stack.append(.buildApply(op: op, indices: indices, argCount: items.count - 1))
                    for argID in items.dropFirst().reversed() { stack.append(.visit(argID)) }
            }
        }

        private func pushLet(_ items: [Int], stack: inout [TermFrame]) throws(SATError) {
            guard items.count == 3, let bindList = arena.listSlice(items[1]) else {
                throw .parseError("invalid let expression")
            }
            let pairs = try parseNamedPairs(bindList, context: "let binding")
            stack.append(.buildLet(names: pairs.map(\.0)))
            stack.append(.visit(items[2]))
            for (_, v) in pairs.reversed() { stack.append(.visit(v)) }
        }
    }
}
