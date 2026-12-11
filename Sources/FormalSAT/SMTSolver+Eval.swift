internal import FormalSupport

extension SMTSolver {
    private enum EvalFrame {
        case visit(Int)
        case apply(op: String, indices: [Int], argCount: Int, termID: Int)
        case enterLet(names: [String], body: Int)
        case exitLet(saved: [(String, BitValue?)])
    }

    private struct EvalState {
        let terms: [SMTTerm]
        var env: [String: BitValue]
        var memo: [Int: BitValue]
        var blaster: BitBlaster
        var budget: Budget
        var letDepth = 0
        var stack: [EvalFrame] = []
        var results: [BitValue] = []

        mutating func pushVisit(_ id: Int) throws(SATError) {
            if letDepth == 0, let cached = memo[id] {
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
                    guard let v = env[name] else { throw .typeError("unbound SMT symbol `\(name)`") }
                    results.append(v)
                case .apply(let op, let indices, let args):
                    stack.append(.apply(op: op, indices: indices, argCount: args.count, termID: id))
                    for arg in args.reversed() { stack.append(.visit(arg)) }
                case .letExpr(let bindings, let body):
                    stack.append(.enterLet(names: bindings.map(\.0), body: body))
                    for (_, rhs) in bindings.reversed() { stack.append(.visit(rhs)) }
            }
        }

        private mutating func record(_ id: Int, _ val: BitValue) {
            if letDepth == 0 { memo[id] = val }
            results.append(val)
        }
    }

    static func evalTerm(
        _ rootID: Int,
        terms: [SMTTerm],
        env initialEnv: [String: BitValue],
        memo: inout [Int: BitValue],
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) -> BitValue {
        var st = EvalState(
            terms: terms,
            env: initialEnv,
            memo: memo,
            blaster: blaster,
            budget: budget,
            stack: [.visit(rootID)]
        )

        while let frame = st.stack.popLast() {
            do { try st.budget.consumeSteps(operation: "SMTSolver.evalTerm") } catch { throw .limit(error) }
            switch frame {
                case .visit(let id):
                    try st.pushVisit(id)
                case .apply(let op, let indices, let argCount, let termID):
                    guard argCount <= st.results.count else { throw .typeError("eval stack underflow") }
                    let args = Array(st.results[(st.results.count - argCount)...])
                    st.results.removeLast(argCount)
                    let out = try evalOp(op, indices: indices, args: args, blaster: &st.blaster, budget: &st.budget)
                    if st.letDepth == 0 { st.memo[termID] = out }
                    st.results.append(out)
                case .enterLet(let names, let body):
                    guard names.count <= st.results.count else { throw .typeError("let eval underflow") }
                    let vals = Array(st.results[(st.results.count - names.count)...])
                    st.results.removeLast(names.count)
                    var saved: [(String, BitValue?)] = []
                    for (name, val) in zip(names, vals) {
                        saved.append((name, st.env[name]))
                        st.env[name] = val
                    }
                    st.letDepth += 1
                    st.stack.append(.exitLet(saved: saved))
                    st.stack.append(.visit(body))
                case .exitLet(let saved):
                    for (name, prev) in saved {
                        if let prev { st.env[name] = prev } else { st.env.removeValue(forKey: name) }
                    }
                    st.letDepth -= 1
            }
        }
        memo = st.memo
        blaster = st.blaster
        budget = st.budget
        guard let finalVal = st.results.last else { throw .typeError("empty SMT evaluation result") }
        return finalVal
    }
}
