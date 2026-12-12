internal import FormalSupport
internal import TLACore

extension TLAEvaluator {
    func startIter(_ spec: IterSpec, stack: inout [EvalFrame], results: inout [TLAValue]) throws(TLAError) {
        guard case .set(var domain) = results.popLast() else { throw .evalError("domain must be a set") }
        guard !domain.isEmpty else {
            switch spec.mode {
                case .exists: results.append(.bool(false))
                case .forall: results.append(.bool(true))
                case .choose: throw .evalError("CHOOSE over empty domain")
                case .setFilter: results.append(.set([]))
                case .funcBuild: results.append(.function([]))
            }
            return
        }
        let first = domain.removeFirst()
        var nextEnv = spec.env
        nextEnv[spec.variable] = first
        stack.append(.iterStep(spec, current: first, remaining: domain, acc: []))
        stack.append(.eval(spec.body, nextEnv))
    }

    func advanceIter(
        _ spec: IterSpec,
        current: TLAValue,
        remaining: [TLAValue],
        acc: [(TLAValue, TLAValue)],
        stack: inout [EvalFrame],
        results: inout [TLAValue]
    ) throws(TLAError) {
        guard let bodyVal = results.popLast() else { throw .evalError("missing iterator body value") }
        var nextAcc = acc
        switch spec.mode {
            case .exists:
                guard case .bool(let ok) = bodyVal else { throw .evalError("\\E body must be Bool") }
                if ok {
                    results.append(.bool(true))
                    return
                }
            case .forall:
                guard case .bool(let ok) = bodyVal else { throw .evalError("\\A body must be Bool") }
                if !ok {
                    results.append(.bool(false))
                    return
                }
            case .choose:
                guard case .bool(let ok) = bodyVal else { throw .evalError("CHOOSE predicate must be Bool") }
                if ok {
                    results.append(current)
                    return
                }
            case .setFilter:
                guard case .bool(let ok) = bodyVal else { throw .evalError("set filter predicate must be Bool") }
                if ok { nextAcc.append((current, current)) }
            case .funcBuild:
                nextAcc.append((current, bodyVal))
        }
        var rest = remaining
        guard !rest.isEmpty else {
            switch spec.mode {
                case .exists: results.append(.bool(false))
                case .forall: results.append(.bool(true))
                case .choose: throw .evalError("CHOOSE found no satisfying element")
                case .setFilter: results.append(.makeSet(nextAcc.map(\.0)))
                case .funcBuild: results.append(.makeFunction(nextAcc))
            }
            return
        }
        let next = rest.removeFirst()
        var nextEnv = spec.env
        nextEnv[spec.variable] = next
        stack.append(.iterStep(spec, current: next, remaining: rest, acc: nextAcc))
        stack.append(.eval(spec.body, nextEnv))
    }

    static let standardBuiltins: Set<String> = [
        "Len", "Head", "Tail", "Append", "SubSeq",
        "IsFiniteSet", "Cardinality",
        "ToString", "Assert", "Permutations",
        "IsABag", "BagToSet", "SetToBag", "BagCardinality", "BagIn", "CopiesIn"
    ]

    func stepEvalCompound(_ expr: TLAExpr, env: [String: TLAValue], stack: inout [EvalFrame]) throws(TLAError) {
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
                if Self.standardBuiltins.contains(name) {
                    stack.append(.finishBuiltinCall(name: name, count: args.count))
                    for a in args.reversed() { stack.append(.eval(a, env)) }
                } else if let def = module.definitions[name], def.parameters.count == args.count {
                    stack.append(.finishCall(def, env))
                    for a in args.reversed() { stack.append(.eval(a, env)) }
                } else {
                    throw .evalError("unknown operator `\(name)`")
                }
            case .exists(let v, let dom, let body):
                pushIter(.exists, variable: v, domain: dom, body: body, env: env, stack: &stack)
            case .forall(let v, let dom, let body):
                pushIter(.forall, variable: v, domain: dom, body: body, env: env, stack: &stack)
            case .choose(let v, let dom, let body):
                pushIter(.choose, variable: v, domain: dom, body: body, env: env, stack: &stack)
            case .setFilter(let v, let dom, let pred):
                pushIter(.setFilter, variable: v, domain: dom, body: pred, env: env, stack: &stack)
            case .funcLiteral(let v, let dom, let body):
                pushIter(.funcBuild, variable: v, domain: dom, body: body, env: env, stack: &stack)
            default:
                break
        }
    }

    private func pushIter(
        _ mode: IterMode,
        variable: String,
        domain: Int,
        body: Int,
        env: [String: TLAValue],
        stack: inout [EvalFrame]
    ) {
        stack.append(.iterStart(IterSpec(mode: mode, variable: variable, body: body, env: env)))
        stack.append(.eval(domain, env))
    }

    func pushCaseArms(_ arms: [TLAExpr.CaseArm], env: [String: TLAValue], stack: inout [EvalFrame]) throws(TLAError) {
        guard let first = arms.first else { throw .evalError("no CASE arm matched") }
        if let cond = first.condition {
            stack.append(.caseCheck(body: first.body, rest: Array(arms.dropFirst()), env))
            stack.append(.eval(cond, env))
        } else {
            stack.append(.eval(first.body, env))
        }
    }

    /// Expands `UNCHANGED vars` when a name refers to a 0-arg operator whose body is `<<v1, v2, ...>>`.
    func expandUnchangedVars(_ names: [String]) -> [String] {
        var expanded: [String] = []
        for name in names {
            if let def = module.definitions[name], def.parameters.isEmpty,
                def.body >= 0, def.body < module.exprs.count,
                case .tupleLiteral(let elems) = module.exprs[def.body]
            {
                for elemID in elems {
                    if elemID >= 0, elemID < module.exprs.count, case .ident(let v) = module.exprs[elemID] {
                        expanded.append(v)
                    }
                }
            } else {
                expanded.append(name)
            }
        }
        return expanded
    }
}
