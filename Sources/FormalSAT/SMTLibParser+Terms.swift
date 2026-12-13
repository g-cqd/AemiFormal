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
                    guard items.count == 2, case .atom(let logic) = items[1] else {
                        throw .parseError("invalid set-logic command")
                    }
                    script.commands.append(.setLogic(logic))
                case "declare-const":
                    guard items.count == 3, case .atom(let name) = items[1] else {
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
                    script.commands.append(.checkSat)
                case "get-model":
                    script.commands.append(.getModel)
                case "get-value":
                    guard items.count == 2, case .list(let symItems) = items[1] else {
                        throw .parseError("get-value expects a list of symbols")
                    }
                    var names: [String] = []
                    for sym in symItems {
                        guard case .atom(let n) = sym else {
                            throw .parseError("get-value expects symbol names")
                        }
                        names.append(n)
                    }
                    script.commands.append(.getValue(names))
                case "exit", "set-option", "set-info":
                    break
                default:
                    throw .unsupportedOperator("SMT command `\(cmd)`")
            }
        }

        private mutating func parseDeclareFun(_ items: [SExpr]) throws(SATError) {
            guard items.count == 4, case .atom(let name) = items[1], case .list(let paramExprs) = items[2] else {
                throw .parseError("invalid declare-fun command")
            }
            var params: [SMTSort] = []
            for p in paramExprs { params.append(try parseSort(p)) }
            let resultSort = try parseSort(items[3])
            if params.isEmpty {
                script.commands.append(.declareConst(name: name, sort: resultSort))
            } else {
                script.commands.append(.declareFun(name: name, params: params, result: resultSort))
            }
        }

        private mutating func parseDefineFun(_ items: [SExpr]) throws(SATError) {
            guard items.count == 5, case .atom(let name) = items[1], case .list(let paramExprs) = items[2] else {
                throw .parseError("invalid define-fun command")
            }
            var params: [SMTCommand.Param] = []
            for p in paramExprs {
                guard case .list(let pair) = p, pair.count == 2, case .atom(let pName) = pair[0] else {
                    throw .parseError("invalid define-fun parameter")
                }
                params.append(.init(name: pName, sort: try parseSort(pair[1])))
            }
            let resultSort = try parseSort(items[3])
            let bodyID = try parseTerm(items[4])
            script.commands.append(.defineFun(name: name, params: params, result: resultSort, body: bodyID))
        }

        private func parseOptionalCount(_ items: [SExpr]) throws(SATError) -> Int {
            if items.count == 1 { return 1 }
            guard items.count == 2, case .atom(let s) = items[1], let n = Int(s), n >= 0 else {
                throw .parseError("invalid push/pop depth")
            }
            return n
        }

        private func parseScalarSort(_ expr: SExpr) throws(SATError) -> SMTSort.ScalarSort {
            switch expr {
                case .atom("Bool"): return .bool
                case .list(let items) where items.count == 3:
                    if case .atom("_") = items[0], case .atom("BitVec") = items[1],
                        case .atom(let wStr) = items[2], let w = Int(wStr), w > 0
                    {
                        return .bitVec(w)
                    }
                    throw .parseError("unsupported scalar sort")
                default:
                    throw .parseError("unsupported scalar sort")
            }
        }

        private func parseSort(_ expr: SExpr) throws(SATError) -> SMTSort {
            if case .list(let items) = expr, items.count == 3, case .atom("Array") = items[0] {
                return .array(index: try parseScalarSort(items[1]), element: try parseScalarSort(items[2]))
            }
            return try parseScalarSort(expr).asSort
        }

        private enum TermFrame {
            case visit(SExpr)
            case buildApply(op: String, indices: [Int], argCount: Int)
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
                        let args = Array(results[(results.count - argCount)...])
                        results.removeLast(argCount)
                        results.append(try intern(.apply(op: op, indices: indices, args: args)))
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
                    let (op, indices) = try parseOperatorHead(head)
                    stack.append(.buildApply(op: op, indices: indices, argCount: items.count - 1))
                    for arg in items.dropFirst().reversed() { stack.append(.visit(arg)) }
            }
        }

        private func pushLet(_ items: [SExpr], stack: inout [TermFrame]) throws(SATError) {
            guard items.count == 3, case .list(let bindList) = items[1] else {
                throw .parseError("invalid let expression")
            }
            var names: [String] = []
            var valExprs: [SExpr] = []
            for entry in bindList {
                guard case .list(let pair) = entry, pair.count == 2, case .atom(let name) = pair[0] else {
                    throw .parseError("invalid let binding")
                }
                names.append(name)
                valExprs.append(pair[1])
            }
            stack.append(.buildLet(names: names))
            stack.append(.visit(items[2]))
            for v in valExprs.reversed() { stack.append(.visit(v)) }
        }

        private func parseOperatorHead(_ head: SExpr) throws(SATError) -> (String, [Int]) {
            switch head {
                case .atom(let op): return (op, [])
                case .list(let parts) where parts.count == 3:
                    if case .atom("as") = parts[0], case .atom("const") = parts[1] {
                        guard case .array(let idxSort, let elemSort) = try parseSort(parts[2]) else {
                            throw .parseError("`as const` requires an (Array Index Element) sort")
                        }
                        let idxCode = encodeScalarSortCode(idxSort)
                        let elemCode = encodeScalarSortCode(elemSort)
                        return ("const_array", [idxCode, elemCode])
                    }
                    guard case .atom("_") = parts[0], case .atom(let op) = parts[1] else {
                        throw .parseError("invalid indexed operator")
                    }
                    guard case .atom(let s) = parts[2], let idx = Int(s) else {
                        throw .parseError("non-integer operator index")
                    }
                    return (op, [idx])
                case .list(let parts) where parts.count > 3:
                    guard case .atom("_") = parts[0], case .atom(let op) = parts[1] else {
                        throw .parseError("invalid indexed operator")
                    }
                    var indices: [Int] = []
                    for p in parts.dropFirst(2) {
                        guard case .atom(let s) = p, let idx = Int(s) else {
                            throw .parseError("non-integer operator index")
                        }
                        indices.append(idx)
                    }
                    return (op, indices)
                default:
                    throw .parseError("invalid term operator head")
            }
        }

        private func encodeScalarSortCode(_ sort: SMTSort.ScalarSort) -> Int {
            switch sort {
                case .bool: return 0
                case .bitVec(let w): return w
            }
        }

        private mutating func parseAtomTerm(_ s: String) throws(SATError) -> Int {
            if s == "true" { return try intern(.boolLit(true)) }
            if s == "false" { return try intern(.boolLit(false)) }
            if s.hasPrefix("#x") { return try intern(.bvLit(try SMTLibParser.decodeHexBits(String(s.dropFirst(2))))) }
            if s.hasPrefix("#b") { return try intern(.bvLit(try SMTLibParser.decodeBinBits(String(s.dropFirst(2))))) }
            return try intern(.symbol(s))
        }

        private mutating func parseIndexedConstant(_ items: [SExpr]) throws(SATError) -> Int {
            guard items.count == 3,
                case .atom(let bvTok) = items[1], bvTok.hasPrefix("bv"),
                case .atom(let wTok) = items[2], let width = Int(wTok), width > 0
            else {
                throw .parseError("invalid indexed constant")
            }
            return try intern(.bvLit(try SMTLibParser.decodeDecimalBits(String(bvTok.dropFirst(2)), width: width)))
        }
    }
}
