public import FormalSupport
public import TLACore

/// Strictly iterative TLA+ expression evaluator (ADR-0003: zero recursion, bounded by ``Budget``).
public struct TLAEvaluator: Sendable {
    enum EvalFrame {
        case eval(Int, [String: TLAValue])
        case unary(TLAExpr.UnaryOp)
        case binary(TLAExpr.BinaryOp)
        case shortCircuitAnd(rhs: Int, [String: TLAValue])
        case shortCircuitOr(rhs: Int, [String: TLAValue])
        case shortCircuitImplies(rhs: Int, [String: TLAValue])
        case ifBranch(thenID: Int, elseID: Int, [String: TLAValue])
        case buildSet(Int)
        case buildTuple(Int)
        case buildRecord([String])
        case field(String)
        case finishCall(TLAModule.Definition, [String: TLAValue])
        case quantifierStart(QuantifierState)
        case quantifierStep(QuantifierState, remaining: [TLAValue])
    }

    struct QuantifierState {
        let isExists: Bool
        let variable: String
        let body: Int
        let env: [String: TLAValue]
    }

    public let module: TLAModule
    public let constants: [String: TLAValue]
    public var budget: Budget

    public init(module: TLAModule, constants: [String: TLAValue] = [:], budget: Budget = Budget()) {
        self.module = module
        self.constants = constants
        self.budget = budget
    }

    /// Evaluates expression `exprID` in `state` (with optional `nextState` for primed variables).
    public mutating func eval(
        _ exprID: Int,
        state: [String: TLAValue],
        nextState: [String: TLAValue]? = nil,
        bindings: [String: TLAValue] = [:]
    ) throws(TLAError) -> TLAValue {
        var stack: [EvalFrame] = [.eval(exprID, bindings)]
        var results: [TLAValue] = []

        while let frame = stack.popLast() {
            do {
                try budget.consumeSteps(operation: "TLAEvaluator.eval")
                try budget.checkDepth(stack.count, operation: "TLAEvaluator.eval")
            } catch { throw .limit(error) }
            switch frame {
                case .eval(let id, let env):
                    try stepEvalExpr(id, env: env, state: state, nextState: nextState, stack: &stack, results: &results)
                default:
                    try stepEvalContinuation(frame, stack: &stack, results: &results)
            }
        }
        guard let final = results.last else { throw .evalError("expression produced no value") }
        return final
    }

    private mutating func stepEvalExpr(
        _ id: Int,
        env: [String: TLAValue],
        state: [String: TLAValue],
        nextState: [String: TLAValue]?,
        stack: inout [EvalFrame],
        results: inout [TLAValue]
    ) throws(TLAError) {
        guard id >= 0, id < module.exprs.count else { throw .evalError("invalid expression id \(id)") }
        switch module.exprs[id] {
            case .bool(let b): results.append(.bool(b))
            case .int(let n): results.append(.int(n))
            case .string(let s): results.append(.string(s))
            case .ident(let name):
                if let v = env[name] ?? state[name] ?? constants[name] {
                    results.append(v)
                } else if let def = module.definitions[name], def.parameters.isEmpty {
                    stack.append(.eval(def.body, env))
                } else {
                    throw .evalError("unbound identifier `\(name)`")
                }
            case .primed(let name):
                guard let next = nextState, let v = next[name] else {
                    throw .evalError("primed `\(name)'` without next state")
                }
                results.append(v)
            case .unary(let op, let inner):
                stack.append(.unary(op))
                stack.append(.eval(inner, env))
            case .binary(let op, let lhs, let rhs):
                pushBinary(op: op, lhs: lhs, rhs: rhs, env: env, stack: &stack)
            case .ifThenElse(let cond, let thenB, let elseB):
                stack.append(.ifBranch(thenID: thenB, elseID: elseB, env))
                stack.append(.eval(cond, env))
            case .setLiteral(let elems):
                stack.append(.buildSet(elems.count))
                for elem in elems.reversed() { stack.append(.eval(elem, env)) }
            case .tupleLiteral(let elems):
                stack.append(.buildTuple(elems.count))
                for elem in elems.reversed() { stack.append(.eval(elem, env)) }
            case .recordLiteral(let pairs):
                stack.append(.buildRecord(pairs.map(\.key)))
                for entry in pairs.reversed() { stack.append(.eval(entry.expr, env)) }
            case .fieldAccess(let base, let field):
                stack.append(.field(field))
                stack.append(.eval(base, env))
            case .unchanged(let vars):
                guard let next = nextState else { throw .evalError("UNCHANGED without next state") }
                results.append(.bool(vars.allSatisfy { state[$0] != nil && state[$0] == next[$0] }))
            case .call(let name, let args):
                guard let def = module.definitions[name], def.parameters.count == args.count else {
                    throw .evalError("unknown operator `\(name)`")
                }
                stack.append(.finishCall(def, env))
                for arg in args.reversed() { stack.append(.eval(arg, env)) }
            case .exists(let v, let dom, let body):
                stack.append(.quantifierStart(QuantifierState(isExists: true, variable: v, body: body, env: env)))
                stack.append(.eval(dom, env))
            case .forall(let v, let dom, let body):
                stack.append(.quantifierStart(QuantifierState(isExists: false, variable: v, body: body, env: env)))
                stack.append(.eval(dom, env))
        }
    }

    private func pushBinary(op: TLAExpr.BinaryOp, lhs: Int, rhs: Int, env: [String: TLAValue], stack: inout [EvalFrame])
    {
        if op == .and {
            stack.append(.shortCircuitAnd(rhs: rhs, env))
            stack.append(.eval(lhs, env))
        } else if op == .or {
            stack.append(.shortCircuitOr(rhs: rhs, env))
            stack.append(.eval(lhs, env))
        } else if op == .implies {
            stack.append(.shortCircuitImplies(rhs: rhs, env))
            stack.append(.eval(lhs, env))
        } else {
            stack.append(.binary(op))
            stack.append(.eval(rhs, env))
            stack.append(.eval(lhs, env))
        }
    }

    private mutating func stepEvalContinuation(
        _ frame: EvalFrame,
        stack: inout [EvalFrame],
        results: inout [TLAValue]
    ) throws(TLAError) {
        switch frame {
            case .eval: break
            case .unary(let op):
                guard let val = results.popLast() else { throw .evalError("stack underflow") }
                results.append(try applyUnary(op, val))
            case .binary(let op):
                guard let rhs = results.popLast(), let lhs = results.popLast() else {
                    throw .evalError("stack underflow")
                }
                results.append(try applyBinary(op, lhs, rhs))
            case .shortCircuitAnd(let rhs, let env):
                guard case .bool(let b) = results.popLast() else { throw .evalError("`/\\` expects Bool") }
                if !b { results.append(.bool(false)) } else { stack.append(.eval(rhs, env)) }
            case .shortCircuitOr(let rhs, let env):
                guard case .bool(let b) = results.popLast() else { throw .evalError("`\\/` expects Bool") }
                if b { results.append(.bool(true)) } else { stack.append(.eval(rhs, env)) }
            case .shortCircuitImplies(let rhs, let env):
                guard case .bool(let b) = results.popLast() else { throw .evalError("`=>` expects Bool") }
                if !b { results.append(.bool(true)) } else { stack.append(.eval(rhs, env)) }
            case .ifBranch(let thenID, let elseID, let env):
                guard case .bool(let cond) = results.popLast() else { throw .evalError("IF expects Bool") }
                stack.append(.eval(cond ? thenID : elseID, env))
            case .buildSet(let count):
                results.append(.makeSet(try popValues(count, from: &results)))
            case .buildTuple(let count):
                results.append(.tuple(try popValues(count, from: &results)))
            case .buildRecord(let keys):
                results.append(.makeRecord(Array(zip(keys, try popValues(keys.count, from: &results)))))
            case .field(let name):
                guard case .record(let fields) = results.popLast(), let f = fields.first(where: { $0.key == name })
                else {
                    throw .evalError("missing record field `.\(name)`")
                }
                results.append(f.value)
            case .finishCall(let def, let outerEnv):
                var callEnv = outerEnv
                for (p, v) in zip(def.parameters, try popValues(def.parameters.count, from: &results)) {
                    callEnv[p] = v
                }
                stack.append(.eval(def.body, callEnv))
            case .quantifierStart(let q):
                try startQuantifier(q, stack: &stack, results: &results)
            case .quantifierStep(let q, let remaining):
                try advanceQuantifier(q, remaining: remaining, stack: &stack, results: &results)
        }
    }

    private func startQuantifier(_ q: QuantifierState, stack: inout [EvalFrame], results: inout [TLAValue])
        throws(TLAError)
    {
        guard case .set(var domain) = results.popLast() else { throw .evalError("quantifier domain must be a set") }
        guard !domain.isEmpty else {
            results.append(.bool(!q.isExists))
            return
        }
        var nextEnv = q.env
        nextEnv[q.variable] = domain.removeFirst()
        stack.append(.quantifierStep(q, remaining: domain))
        stack.append(.eval(q.body, nextEnv))
    }

    private func advanceQuantifier(
        _ q: QuantifierState,
        remaining: [TLAValue],
        stack: inout [EvalFrame],
        results: inout [TLAValue]
    ) throws(TLAError) {
        guard case .bool(let satisfied) = results.popLast() else { throw .evalError("quantifier body must be Bool") }
        if q.isExists && satisfied {
            results.append(.bool(true))
            return
        }
        if !q.isExists && !satisfied {
            results.append(.bool(false))
            return
        }
        var rest = remaining
        guard !rest.isEmpty else {
            results.append(.bool(!q.isExists))
            return
        }
        var nextEnv = q.env
        nextEnv[q.variable] = rest.removeFirst()
        stack.append(.quantifierStep(q, remaining: rest))
        stack.append(.eval(q.body, nextEnv))
    }

    private func popValues(_ count: Int, from stack: inout [TLAValue]) throws(TLAError) -> [TLAValue] {
        guard stack.count >= count else { throw .evalError("value stack underflow") }
        let slice = Array(stack[(stack.count - count)...])
        stack.removeLast(count)
        return slice
    }
}
