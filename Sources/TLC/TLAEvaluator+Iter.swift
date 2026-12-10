internal import FormalSupport
internal import TLACore

extension TLAEvaluator {
    func startIter(_ spec: IterSpec, stack: inout [EvalFrame], results: inout [TLAValue]) throws(TLAError) {
        guard case .set(var domain) = results.popLast() else { throw .evalError("domain must be a set") }
        guard !domain.isEmpty else {
            switch spec.mode {
                case .exists: results.append(.bool(false))
                case .forall: results.append(.bool(true))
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
