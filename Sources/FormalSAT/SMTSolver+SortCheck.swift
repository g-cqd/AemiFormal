internal import FormalSupport

extension SMTSolver {
    private static let reservedBuiltins: Set<String> = [
        "true", "false", "not", "and", "or", "=>", "xor", "=", "distinct", "ite",
        "select", "store", "extract", "zero_extend", "sign_extend", "concat",
        "bvnot", "bvneg", "bvand", "bvor", "bvxor", "bvadd", "bvsub", "bvmul",
        "bvshl", "bvlshr", "bvashr", "bvudiv", "bvurem", "bvsdiv", "bvsrem",
        "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge"
    ]

    static func ensureFreshDeclaration(_ name: String, in state: ActiveState) throws(SATError) {
        guard !reservedBuiltins.contains(name) else {
            throw .typeError("cannot redeclare reserved SMT symbol `\(name)`")
        }
        guard state.declared[name] == nil, state.ufDecls[name] == nil, state.ufDefs[name] == nil else {
            throw .typeError("duplicate SMT declaration `\(name)`")
        }
    }

    private enum SortFrame {
        case visit(Int)
        case finishApply(id: Int, op: String, indices: [Int], argCount: Int)
        case finishConstArray(id: Int, index: SMTSort.ScalarSort, element: SMTSort.ScalarSort)
        case enterLet(names: [String], body: Int)
        case exitLet(saved: [(String, SMTSort?)])
    }

    static func inferSort(
        term rootID: Int,
        terms: [SMTTerm],
        state: ActiveState,
        initialLocals: [String: SMTSort] = [:],
        budget: inout Budget
    ) throws(SATError) -> SMTSort {
        var locals = initialLocals
        var stack: [SortFrame] = [.visit(rootID)]
        var results: [SMTSort] = []
        var memo: [Int: SMTSort] = [:]

        while let frame = stack.popLast() {
            do { try budget.consumeSteps(operation: "SMTSolver.sortCheck") } catch { throw .limit(error) }
            switch frame {
                case .visit(let id):
                    if locals.isEmpty, let cached = memo[id] {
                        results.append(cached)
                        continue
                    }
                    guard id >= 0, id < terms.count else { throw .typeError("invalid term id \(id)") }
                    try visitSortTerm(
                        id,
                        term: terms[id],
                        state: state,
                        locals: locals,
                        stack: &stack,
                        results: &results
                    )
                case .finishConstArray(let id, let idxSort, let elemSort):
                    guard let valSort = results.popLast() else { throw .typeError("sort stack underflow") }
                    guard valSort == elemSort.asSort else {
                        throw .typeError("`as const` default value sort mismatch")
                    }
                    let sort: SMTSort = .array(index: idxSort, element: elemSort)
                    if locals.isEmpty { memo[id] = sort }
                    results.append(sort)
                case .finishApply(let id, let op, let indices, let argCount):
                    guard argCount <= results.count else { throw .typeError("sort stack underflow") }
                    let argSorts = Array(results[(results.count - argCount)...])
                    results.removeLast(argCount)
                    let sort = try checkApplySort(op: op, indices: indices, args: argSorts, state: state)
                    if locals.isEmpty { memo[id] = sort }
                    results.append(sort)
                case .enterLet(let names, let body):
                    guard names.count <= results.count else { throw .typeError("let sort stack underflow") }
                    let valSorts = Array(results[(results.count - names.count)...])
                    results.removeLast(names.count)
                    var seen: Set<String> = []
                    var saved: [(String, SMTSort?)] = []
                    for (name, sort) in zip(names, valSorts) {
                        guard seen.insert(name).inserted else {
                            throw .parseError("duplicate let binding `\(name)`")
                        }
                        saved.append((name, locals[name]))
                        locals[name] = sort
                    }
                    stack.append(.exitLet(saved: saved))
                    stack.append(.visit(body))
                case .exitLet(let saved):
                    for (name, prev) in saved.reversed() {
                        if let prev { locals[name] = prev } else { locals.removeValue(forKey: name) }
                    }
            }
        }
        guard let finalSort = results.last else { throw .typeError("empty sort inference result") }
        return finalSort
    }

    private static func visitSortTerm(
        _ id: Int,
        term: SMTTerm,
        state: ActiveState,
        locals: [String: SMTSort],
        stack: inout [SortFrame],
        results: inout [SMTSort]
    ) throws(SATError) {
        switch term {
            case .boolLit:
                results.append(.bool)
            case .bvLit(let bits):
                results.append(.bitVec(bits.count))
            case .symbol(let name):
                if let s = locals[name] {
                    results.append(s)
                } else if let s = state.declared[name] {
                    results.append(s)
                } else if let def = state.ufDefs[name], def.params.isEmpty {
                    results.append(def.result)
                } else {
                    throw .typeError("unbound SMT symbol `\(name)`")
                }
            case .constArray(let idx, let elem, let valID):
                stack.append(.finishConstArray(id: id, index: idx, element: elem))
                stack.append(.visit(valID))
            case .apply(let op, let indices, let args):
                stack.append(.finishApply(id: id, op: op, indices: indices, argCount: args.count))
                for a in args.reversed() { stack.append(.visit(a)) }
            case .letExpr(let bindings, let body):
                stack.append(.enterLet(names: bindings.map(\.0), body: body))
                for (_, rhs) in bindings.reversed() { stack.append(.visit(rhs)) }
        }
    }

    // swiftlint:disable:next cyclomatic_complexity
    private static func checkApplySort(
        op: String,
        indices: [Int],
        args: [SMTSort],
        state: ActiveState
    ) throws(SATError) -> SMTSort {
        switch op {
            case "not", "and", "or", "=>", "xor":
                for a in args { guard a == .bool else { throw .typeError("`\(op)` requires Bool arguments") } }
                return .bool
            case "=", "distinct":
                guard let first = args.first else { throw .typeError("`\(op)` requires arguments") }
                for a in args.dropFirst() {
                    guard a == first else { throw .typeError("`\(op)` operand sort mismatch") }
                }
                return .bool
            case "ite":
                guard args.count == 3, args[0] == .bool, args[1] == args[2] else {
                    throw .typeError("`ite` requires (Bool, T, T)")
                }
                return args[1]
            case "select":
                guard args.count == 2, case .array(let idx, let elem) = args[0], args[1] == idx.asSort else {
                    throw .typeError("`select` sort mismatch")
                }
                return elem.asSort
            case "store":
                guard args.count == 3, case .array(let idx, let elem) = args[0],
                    args[1] == idx.asSort, args[2] == elem.asSort
                else {
                    throw .typeError("`store` sort mismatch")
                }
                return args[0]
            case "bvnot", "bvneg":
                guard args.count == 1, case .bitVec(let w) = args[0] else {
                    throw .typeError("`\(op)` requires 1 BitVec argument")
                }
                return .bitVec(w)
            case "bvand", "bvor", "bvxor", "bvadd", "bvmul":
                guard let first = args.first, case .bitVec(let w) = first else {
                    throw .typeError("`\(op)` requires BitVec arguments")
                }
                for a in args.dropFirst() {
                    guard a == .bitVec(w) else { throw .typeError("`\(op)` bit-vector width mismatch") }
                }
                return .bitVec(w)
            case "bvsub", "bvshl", "bvlshr", "bvashr", "bvudiv", "bvurem", "bvsdiv", "bvsrem":
                guard args.count == 2, case .bitVec(let w) = args[0], args[1] == .bitVec(w) else {
                    throw .typeError("`\(op)` requires two matching BitVec arguments")
                }
                return .bitVec(w)
            case "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge":
                guard args.count == 2, case .bitVec(let w) = args[0], args[1] == .bitVec(w) else {
                    throw .typeError("`\(op)` requires two matching BitVec arguments")
                }
                return .bool
            case "extract":
                guard args.count == 1, indices.count == 2, case .bitVec(let w) = args[0],
                    indices[1] >= 0, indices[0] >= indices[1], indices[0] < w
                else {
                    throw .typeError("invalid `extract` sort or bounds")
                }
                return .bitVec(indices[0] - indices[1] + 1)
            case "zero_extend", "sign_extend":
                guard args.count == 1, indices.count == 1, indices[0] >= 0,
                    case .bitVec(let w) = args[0], indices[0] <= SMTLibParser.maxBitVecWidth - w
                else {
                    throw .typeError("invalid `\(op)` sort or width")
                }
                return .bitVec(w + indices[0])
            case "concat":
                var total = 0
                for a in args {
                    guard case .bitVec(let w) = a, w <= SMTLibParser.maxBitVecWidth - total else {
                        throw .typeError("invalid `concat` sort or width")
                    }
                    total += w
                }
                return .bitVec(total)
            default:
                return try checkUserFunSort(op: op, indices: indices, args: args, state: state)
        }
    }

    private static func checkUserFunSort(
        op: String,
        indices: [Int],
        args: [SMTSort],
        state: ActiveState
    ) throws(SATError) -> SMTSort {
        guard indices.isEmpty else { throw .unsupportedOperator("SMT operator `\(op)`") }
        if let def = state.ufDefs[op] {
            guard args.count == def.params.count else { throw .typeError("`\(op)` arity mismatch") }
            for (arg, param) in zip(args, def.params) where arg != param.sort {
                throw .typeError("`\(op)` argument sort mismatch")
            }
            return def.result
        }
        if let decl = state.ufDecls[op] {
            guard args.count == decl.params.count else { throw .typeError("`\(op)` arity mismatch") }
            for (arg, pSort) in zip(args, decl.params) where arg != pSort {
                throw .typeError("`\(op)` argument sort mismatch")
            }
            return decl.result
        }
        throw .unsupportedOperator("SMT operator `\(op)`")
    }
}
