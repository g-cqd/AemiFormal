internal import FormalSupport

extension SMTSolver {
    struct EvalContext {
        let terms: [SMTTerm]
        var env: [String: BitValue]
        var memo: [Int: BitValue] = [:]
        var blaster: BitBlaster
        var theory: TheoryContext
        var budget: Budget
        var scopeDepth = 0
        var stack: [EvalFrame] = []
        var results: [BitValue] = []

        mutating func pushVisit(_ id: Int) throws(SATError) {
            if scopeDepth == 0, let cached = memo[id] {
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
                    if let v = env[name] {
                        results.append(v)
                    } else if let def = theory.ufDefs[name], def.params.isEmpty {
                        stack.append(.visit(def.body))
                    } else {
                        throw .typeError("unbound SMT symbol `\(name)`")
                    }
                case .apply(let op, let indices, let args):
                    if indices.isEmpty, let def = theory.ufDefs[op] {
                        guard args.count == def.params.count else { throw .typeError("`\(op)` arity mismatch") }
                        stack.append(.enterScope(names: def.params.map(\.name), body: def.body))
                        for arg in args.reversed() { stack.append(.visit(arg)) }
                    } else {
                        stack.append(.apply(op: op, indices: indices, argCount: args.count, termID: id))
                        for arg in args.reversed() { stack.append(.visit(arg)) }
                    }
                case .letExpr(let bindings, let body):
                    stack.append(.enterScope(names: bindings.map(\.0), body: body))
                    for (_, rhs) in bindings.reversed() { stack.append(.visit(rhs)) }
            }
        }

        private mutating func record(_ id: Int, _ val: BitValue) {
            if scopeDepth == 0 { memo[id] = val }
            results.append(val)
        }
    }

    enum EvalFrame {
        case visit(Int)
        case apply(op: String, indices: [Int], argCount: Int, termID: Int)
        case enterScope(names: [String], body: Int)
        case exitScope(saved: [(String, BitValue?)])
    }

    static func evalTerm(_ rootID: Int, context: inout EvalContext) throws(SATError) -> BitValue {
        context.stack = [.visit(rootID)]
        context.results = []
        context.scopeDepth = 0

        while let frame = context.stack.popLast() {
            do { try context.budget.consumeSteps(operation: "SMTSolver.evalTerm") } catch { throw .limit(error) }
            switch frame {
                case .visit(let id):
                    try context.pushVisit(id)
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
                    if context.scopeDepth == 0 { context.memo[termID] = out }
                    context.results.append(out)
                case .enterScope(let names, let body):
                    guard names.count <= context.results.count else { throw .typeError("scope eval underflow") }
                    let vals = Array(context.results[(context.results.count - names.count)...])
                    context.results.removeLast(names.count)
                    var saved: [(String, BitValue?)] = []
                    for (name, val) in zip(names, vals) {
                        saved.append((name, context.env[name]))
                        context.env[name] = val
                    }
                    context.scopeDepth += 1
                    context.stack.append(.exitScope(saved: saved))
                    context.stack.append(.visit(body))
                case .exitScope(let saved):
                    for (name, prev) in saved {
                        if let prev { context.env[name] = prev } else { context.env.removeValue(forKey: name) }
                    }
                    context.scopeDepth -= 1
            }
        }
        guard let finalVal = context.results.last else { throw .typeError("empty SMT evaluation result") }
        return finalVal
    }
}
