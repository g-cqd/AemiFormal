internal import FormalSupport

extension SMTSolver {
    struct EvalContext {
        let terms: [SMTTerm]
        /// Global constant bindings (`declare-const` / 0-arg `declare-fun`); never mutated by `let` or `define-fun`.
        var env: [String: BitValue]
        /// Lexical local bindings for the current `let` / `define-fun` scope.
        var localEnv: [String: BitValue] = [:]
        var memo: [Int: BitValue] = [:]
        var blaster: BitBlaster
        var theory: TheoryContext
        var budget: Budget
        var defCallDepth = 0
        var stack: [EvalFrame] = []
        var results: [BitValue] = []

        mutating func pushVisit(_ id: Int) throws(SATError) {
            if localEnv.isEmpty, let cached = memo[id] {
                results.append(cached)
                return
            }
            guard id >= 0, id < terms.count else { throw .typeError("invalid term id \(id)") }
            switch terms[id] {
                case .boolLit(let v):
                    record(id, .bool(v ? blaster.aig.trueLit : blaster.aig.falseLit))
                case .bvLit(let bits):
                    record(id, .bv(blaster.constantBits(bits)))
                case .symbol(let name):
                    if let v = localEnv[name] {
                        results.append(v)
                    } else if let v = env[name] {
                        results.append(v)
                    } else if let def = theory.ufDefs[name], def.params.isEmpty {
                        stack.append(.enterDefCall(names: [], paramSorts: [], body: def.body))
                    } else {
                        throw .typeError("unbound SMT symbol `\(name)`")
                    }
                case .constArray(let idxSort, let elemSort, let valID):
                    stack.append(.buildConstArray(index: idxSort, element: elemSort, termID: id))
                    stack.append(.visit(valID))
                case .apply(let op, let indices, let args):
                    if indices.isEmpty, let def = theory.ufDefs[op] {
                        guard args.count == def.params.count else { throw .typeError("`\(op)` arity mismatch") }
                        stack.append(
                            .enterDefCall(
                                names: def.params.map(\.name),
                                paramSorts: def.params.map(\.sort),
                                body: def.body
                            )
                        )
                        for arg in args.reversed() { stack.append(.visit(arg)) }
                    } else {
                        stack.append(.apply(op: op, indices: indices, argCount: args.count, termID: id))
                        for arg in args.reversed() { stack.append(.visit(arg)) }
                    }
                case .letExpr(let bindings, let body):
                    stack.append(.enterLet(names: bindings.map(\.0), body: body))
                    for (_, rhs) in bindings.reversed() { stack.append(.visit(rhs)) }
            }
        }

        private mutating func record(_ id: Int, _ val: BitValue) {
            if localEnv.isEmpty { memo[id] = val }
            results.append(val)
        }
    }

    enum EvalFrame {
        case visit(Int)
        case apply(op: String, indices: [Int], argCount: Int, termID: Int)
        case buildConstArray(index: SMTSort.ScalarSort, element: SMTSort.ScalarSort, termID: Int)
        case enterLet(names: [String], body: Int)
        case exitLet(saved: [(String, BitValue?)])
        case enterDefCall(names: [String], paramSorts: [SMTSort], body: Int)
        case exitDefCall(savedLocal: [String: BitValue])
    }

    static func evalTerm(_ rootID: Int, context: inout EvalContext) throws(SATError) -> BitValue {
        context.stack = [.visit(rootID)]
        context.results = []
        context.localEnv.removeAll(keepingCapacity: true)
        context.defCallDepth = 0

        while let frame = context.stack.popLast() {
            do { try context.budget.consumeSteps(operation: "SMTSolver.evalTerm") } catch { throw .limit(error) }
            switch frame {
                case .visit(let id):
                    try context.pushVisit(id)
                case .buildConstArray(let idxSort, let elemSort, let termID):
                    guard let val = context.results.popLast(), val.matches(elemSort.asSort),
                        let scalar = val.asScalar
                    else {
                        throw .typeError("`as const` default value sort mismatch")
                    }
                    let out: BitValue = .array(
                        context.theory.constArray(index: idxSort, element: elemSort, defaultValue: scalar)
                    )
                    if context.localEnv.isEmpty { context.memo[termID] = out }
                    context.results.append(out)
                case .apply(let op, let indices, let argCount, let termID):
                    guard argCount <= context.results.count else { throw .typeError("eval stack underflow") }
                    let args = Array(context.results[(context.results.count - argCount)...])
                    context.results.removeLast(argCount)
                    let out = try evalOp(
                        op,
                        indices: indices,
                        args: args,
                        blaster: &context.blaster,
                        theory: &context.theory,
                        budget: &context.budget
                    )
                    if context.localEnv.isEmpty { context.memo[termID] = out }
                    context.results.append(out)
                case .enterLet(let names, let body):
                    guard names.count <= context.results.count else { throw .typeError("scope eval underflow") }
                    let vals = Array(context.results[(context.results.count - names.count)...])
                    context.results.removeLast(names.count)
                    var saved: [(String, BitValue?)] = []
                    for (name, val) in zip(names, vals) {
                        saved.append((name, context.localEnv[name]))
                        context.localEnv[name] = val
                    }
                    context.stack.append(.exitLet(saved: saved))
                    context.stack.append(.visit(body))
                case .exitLet(let saved):
                    for (name, prev) in saved.reversed() {
                        if let prev {
                            context.localEnv[name] = prev
                        } else {
                            context.localEnv.removeValue(forKey: name)
                        }
                    }
                case .enterDefCall(let names, let paramSorts, let body):
                    guard names.count <= context.results.count else { throw .typeError("define-fun eval underflow") }
                    context.defCallDepth += 1
                    do { try context.budget.checkDepth(context.defCallDepth, operation: "SMTSolver.defineFun") } catch {
                        throw .limit(error)
                    }
                    let vals = Array(context.results[(context.results.count - names.count)...])
                    context.results.removeLast(names.count)
                    var nextLocal: [String: BitValue] = [:]
                    nextLocal.reserveCapacity(names.count)
                    for i in 0 ..< names.count {
                        guard vals[i].matches(paramSorts[i]) else {
                            throw .typeError("define-fun parameter `\(names[i])` sort mismatch")
                        }
                        nextLocal[names[i]] = vals[i]
                    }
                    let savedLocal = context.localEnv
                    context.localEnv = nextLocal
                    context.stack.append(.exitDefCall(savedLocal: savedLocal))
                    context.stack.append(.visit(body))
                case .exitDefCall(let savedLocal):
                    context.localEnv = savedLocal
                    context.defCallDepth -= 1
            }
        }
        guard let finalVal = context.results.last else { throw .typeError("empty SMT evaluation result") }
        return finalVal
    }
}
