public import FormalSupport
public import TLACore

/// Strictly iterative TLA+ expression evaluator (ADR-0003: zero recursion, bounded by ``Budget``).
public struct TLAEvaluator: Sendable {
    enum EvalFrame {
        case eval(Int, [String: TLAValue])
        case unary(TLAExpr.UnaryOp)
        case binary(TLAExpr.BinaryOp)
        case shortCircuit(kind: TLAExpr.BinaryOp, rhs: Int, [String: TLAValue])
        case ifBranch(thenID: Int, elseID: Int, [String: TLAValue])
        case letBind(name: String, body: Int, [String: TLAValue])
        case caseCheck(body: Int, rest: [TLAExpr.CaseArm], [String: TLAValue])
        case buildSet(Int)
        case buildTuple(Int)
        case buildRecord([String])
        case buildFuncSet
        case applyFunc
        case applyExcept
        case field(String)
        case finishBuiltinCall(name: String, count: Int)
        case finishCall(TLAModule.Definition, [String: TLAValue])
        case iterStart(IterSpec)
        case iterStep(IterSpec, current: TLAValue, remaining: [TLAValue], acc: [(TLAValue, TLAValue)])
    }

    enum IterMode { case exists, forall, setFilter, funcBuild }

    struct IterSpec {
        let mode: IterMode
        let variable: String
        let body: Int
        let env: [String: TLAValue]
    }

    public let module: TLAModule
    public let constants: [String: TLAValue]
    public let allowModelValues: Bool
    public var budget: Budget

    public init(
        module: TLAModule,
        constants: [String: TLAValue] = [:],
        allowModelValues: Bool = false,
        budget: Budget = Budget()
    ) {
        self.module = module
        self.constants = constants
        self.allowModelValues = allowModelValues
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
                } else if allowModelValues {
                    results.append(.string(name))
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
                if op == .and || op == .or || op == .implies {
                    stack.append(.shortCircuit(kind: op, rhs: rhs, env))
                    stack.append(.eval(lhs, env))
                } else {
                    stack.append(.binary(op))
                    stack.append(.eval(rhs, env))
                    stack.append(.eval(lhs, env))
                }
            case .ifThenElse(let cond, let thenB, let elseB):
                stack.append(.ifBranch(thenID: thenB, elseID: elseB, env))
                stack.append(.eval(cond, env))
            case .letIn(let name, let value, let body):
                stack.append(.letBind(name: name, body: body, env))
                stack.append(.eval(value, env))
            case .caseExpr(let arms):
                try pushCaseArms(arms, env: env, stack: &stack)
            case .unchanged(let vars):
                guard let next = nextState else { throw .evalError("UNCHANGED without next state") }
                let expanded = expandUnchangedVars(vars)
                results.append(.bool(expanded.allSatisfy { state[$0] != nil && state[$0] == next[$0] }))
            default:
                try stepEvalCompound(module.exprs[id], env: env, stack: &stack)
        }
    }

    private func stepEvalCompound(_ expr: TLAExpr, env: [String: TLAValue], stack: inout [EvalFrame]) throws(TLAError) {
        switch expr {
            case .setLiteral(let elems):
                stack.append(.buildSet(elems.count))
                for e in elems.reversed() { stack.append(.eval(e, env)) }
            case .tupleLiteral(let elems):
                stack.append(.buildTuple(elems.count))
                for e in elems.reversed() { stack.append(.eval(e, env)) }
            case .recordLiteral(let pairs):
                stack.append(.buildRecord(pairs.map(\.key)))
                for p in pairs.reversed() { stack.append(.eval(p.expr, env)) }
            case .funcSet(let dom, let cod):
                stack.append(.buildFuncSet)
                stack.append(.eval(cod, env))
                stack.append(.eval(dom, env))
            case .funcApply(let fn, let arg):
                stack.append(.applyFunc)
                stack.append(.eval(arg, env))
                stack.append(.eval(fn, env))
            case .funcExcept(let base, let key, let val):
                stack.append(.applyExcept)
                stack.append(.eval(val, env))
                stack.append(.eval(key, env))
                stack.append(.eval(base, env))
            case .fieldAccess(let base, let field):
                stack.append(.field(field))
                stack.append(.eval(base, env))
            case .call(let name, let args):
                if ["Len", "Head", "Tail", "Append", "SubSeq"].contains(name) {
                    stack.append(.finishBuiltinCall(name: name, count: args.count))
                    for a in args.reversed() { stack.append(.eval(a, env)) }
                } else if let def = module.definitions[name], def.parameters.count == args.count {
                    stack.append(.finishCall(def, env))
                    for a in args.reversed() { stack.append(.eval(a, env)) }
                } else {
                    throw .evalError("unknown operator `\(name)`")
                }
            case .exists(let v, let dom, let body):
                stack.append(.iterStart(IterSpec(mode: .exists, variable: v, body: body, env: env)))
                stack.append(.eval(dom, env))
            case .forall(let v, let dom, let body):
                stack.append(.iterStart(IterSpec(mode: .forall, variable: v, body: body, env: env)))
                stack.append(.eval(dom, env))
            case .setFilter(let v, let dom, let pred):
                stack.append(.iterStart(IterSpec(mode: .setFilter, variable: v, body: pred, env: env)))
                stack.append(.eval(dom, env))
            case .funcLiteral(let v, let dom, let body):
                stack.append(.iterStart(IterSpec(mode: .funcBuild, variable: v, body: body, env: env)))
                stack.append(.eval(dom, env))
            default: break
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
            case .shortCircuit(let kind, let rhs, let env):
                guard case .bool(let b) = results.popLast() else { throw .evalError("boolean operator expects Bool") }
                if (kind == .and && !b) || (kind == .or && b) || (kind == .implies && !b) {
                    results.append(.bool(kind != .and))
                } else {
                    stack.append(.eval(rhs, env))
                }
            case .ifBranch(let thenID, let elseID, let env):
                guard case .bool(let cond) = results.popLast() else { throw .evalError("IF expects Bool") }
                stack.append(.eval(cond ? thenID : elseID, env))
            case .letBind(let name, let body, let env):
                guard let val = results.popLast() else { throw .evalError("missing LET value") }
                var nextEnv = env
                nextEnv[name] = val
                stack.append(.eval(body, nextEnv))
            case .caseCheck(let body, let rest, let env):
                guard case .bool(let matched) = results.popLast() else { throw .evalError("CASE guard must be Bool") }
                if matched {
                    stack.append(.eval(body, env))
                } else {
                    try pushCaseArms(rest, env: env, stack: &stack)
                }
            case .finishBuiltinCall(let name, let count):
                let vals = try popValues(count, from: &results)
                guard let out = try applySequenceBuiltin(name: name, args: vals) else {
                    throw .evalError("invalid arguments to built-in `\(name)`")
                }
                results.append(out)
            case .buildSet(let count): results.append(.makeSet(try popValues(count, from: &results)))
            case .buildTuple(let count): results.append(.tuple(try popValues(count, from: &results)))
            case .buildRecord(let keys):
                results.append(.makeRecord(Array(zip(keys, try popValues(keys.count, from: &results)))))
            case .buildFuncSet:
                guard case .set(let cod) = results.popLast(), case .set(let dom) = results.popLast() else {
                    throw .evalError("`[D -> C]` requires sets")
                }
                results.append(.funcSet(domain: dom, codomain: cod))
            case .applyFunc:
                guard let arg = results.popLast(), let fn = results.popLast() else {
                    throw .evalError("stack underflow")
                }
                results.append(try applyFuncLookup(base: fn, key: arg))
            case .applyExcept:
                guard let val = results.popLast(), let key = results.popLast(), let base = results.popLast() else {
                    throw .evalError("stack underflow")
                }
                results.append(try applyFuncExcept(base: base, key: key, value: val))
            case .field(let name):
                guard let base = results.popLast() else { throw .evalError("stack underflow") }
                results.append(try applyFuncLookup(base: base, key: .string(name)))
            case .finishCall(let def, let outerEnv):
                var callEnv = outerEnv
                for (p, v) in zip(def.parameters, try popValues(def.parameters.count, from: &results)) {
                    callEnv[p] = v
                }
                stack.append(.eval(def.body, callEnv))
            case .iterStart(let spec): try startIter(spec, stack: &stack, results: &results)
            case .iterStep(let spec, let cur, let rem, let acc):
                try advanceIter(spec, current: cur, remaining: rem, acc: acc, stack: &stack, results: &results)
        }
    }

    private func popValues(_ count: Int, from stack: inout [TLAValue]) throws(TLAError) -> [TLAValue] {
        guard stack.count >= count else { throw .evalError("value stack underflow") }
        let slice = Array(stack[(stack.count - count)...])
        stack.removeLast(count)
        return slice
    }
}
