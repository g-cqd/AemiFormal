internal import FormalSupport

extension LeanChecker {
    private enum WhnfCont {
        case proj(fieldIndex: Int, savedArgs: [Int])
        case recursor(info: LeanDeclaration.RecursorInfo, levels: [Int], forwardArgs: [Int], majorIdx: Int)
    }

    /// Iteratively reduces `exprID` to weak head normal form: β, ζ, δ, structure projection, and ι-reduction.
    ///
    /// Strictly non-recursive (uses an explicit continuation stack for projection targets and recursor major premises).
    public mutating func whnf(_ exprID: Int) throws(LeanError) -> Int {
        var current = exprID
        var args: [Int] = []
        var conts: [WhnfCont] = []

        while true {
            do {
                try budget.consumeSteps(operation: "LeanChecker.whnf")
                try budget.checkDepth(args.count + conts.count, operation: "LeanChecker.whnf")
            } catch { throw .limit(error) }

            switch try env.expr(current) {
                case .app(let fn, let arg):
                    args.append(arg)
                    current = fn
                    continue
                case .lam(_, _, let body, _):
                    if let arg = args.popLast() {
                        current = try env.instantiate(body, with: arg, budget: &budget)
                        continue
                    }
                case .letE(_, _, let value, let body):
                    current = try env.instantiate(body, with: value, budget: &budget)
                    continue
                case .proj(_, let fieldIdx, let structExpr):
                    conts.append(.proj(fieldIndex: fieldIdx, savedArgs: args))
                    args = []
                    current = structExpr
                    continue
                case .const(let name, let lvls):
                    if case .definition(_, let params, _, let value) = env.declarations[name],
                        params.count == lvls.count
                    {
                        current = try instantiateDecl(value, params: params, levels: lvls)
                        continue
                    }
                    if case .recursor(let info) = env.declarations[name] {
                        let majorIdx = info.numParams + info.numMotives + info.numMinors + info.numIndices
                        if args.count > majorIdx {
                            let forward = Array(args.reversed())
                            conts.append(.recursor(info: info, levels: lvls, forwardArgs: forward, majorIdx: majorIdx))
                            args = []
                            current = forward[majorIdx]
                            continue
                        }
                    }
                case .bvar, .fvar, .sort, .forallE, .litNat, .litStr:
                    break
            }

            let headNormal = try rebuildApp(head: current, reversedArgs: args)
            guard let cont = conts.popLast() else { return headNormal }
            switch cont {
                case .proj(let fieldIndex, let savedArgs):
                    if let fieldVal = try extractProjectedField(fieldIndex: fieldIndex, fromReduced: headNormal) {
                        current = fieldVal
                        args = savedArgs
                    } else {
                        current = try env.internExpr(
                            .proj(typeName: "", index: fieldIndex, structExpr: headNormal),
                            budget: &budget
                        )
                        args = savedArgs
                        if conts.isEmpty { return try rebuildApp(head: current, reversedArgs: args) }
                    }
                case .recursor(let info, let levels, let forwardArgs, let majorIdx):
                    if let reduced = try applyRecursorRule(
                        info,
                        levels: levels,
                        forwardArgs: forwardArgs,
                        reducedMajor: headNormal
                    ) {
                        current = reduced
                        args = Array(forwardArgs[(majorIdx + 1)...].reversed())
                    } else {
                        let recHead = try env.internExpr(.const(name: info.name, levels: levels), budget: &budget)
                        current = recHead
                        args = Array(forwardArgs.reversed())
                        if conts.isEmpty { return try rebuildApp(head: current, reversedArgs: args) }
                    }
            }
        }
    }

    private mutating func instantiateDecl(_ exprID: Int, params: [String], levels: [Int]) throws(LeanError) -> Int {
        var subst: [String: Int] = [:]
        for (p, l) in zip(params, levels) { subst[p] = l }
        return try env.instantiateExprLevels(exprID, subst: subst, budget: &budget)
    }

    private func collectAppSpine(_ exprID: Int) throws(LeanError) -> (head: Int, args: [Int]) {
        var cur = exprID
        var rev: [Int] = []
        while case .app(let fn, let arg) = try env.expr(cur) {
            rev.append(arg)
            cur = fn
        }
        return (cur, Array(rev.reversed()))
    }

    private func extractProjectedField(fieldIndex: Int, fromReduced reduced: Int) throws(LeanError) -> Int? {
        let (head, applied) = try collectAppSpine(reduced)
        guard case .const(let ctorName, _) = try env.expr(head),
            case .constructor(let info) = env.declarations[ctorName]
        else { return nil }
        let target = info.numParams + fieldIndex
        guard fieldIndex >= 0, fieldIndex < info.numFields, target < applied.count else { return nil }
        return applied[target]
    }

    private mutating func applyRecursorRule(
        _ rec: LeanDeclaration.RecursorInfo,
        levels: [Int],
        forwardArgs: [Int],
        reducedMajor: Int
    ) throws(LeanError) -> Int? {
        let (ctorHead, ctorArgs) = try collectAppSpine(reducedMajor)
        guard case .const(let ctorName, _) = try env.expr(ctorHead),
            case .constructor(let ctorInfo) = env.declarations[ctorName],
            let ruleRHS = rec.rules[ctorName],
            ctorArgs.count == ctorInfo.numParams + ctorInfo.numFields
        else { return nil }
        var result = try instantiateDecl(ruleRHS, params: rec.levelParams, levels: levels)
        let prefixCount = rec.numParams + rec.numMotives + rec.numMinors
        for arg in forwardArgs[0 ..< prefixCount] {
            result = try env.internExpr(.app(fn: result, arg: arg), budget: &budget)
        }
        for field in ctorArgs[ctorInfo.numParams...] {
            result = try env.internExpr(.app(fn: result, arg: field), budget: &budget)
        }
        return result
    }

    private mutating func rebuildApp(head: Int, reversedArgs: [Int]) throws(LeanError) -> Int {
        var out = head
        for arg in reversedArgs.reversed() {
            out = try env.internExpr(.app(fn: out, arg: arg), budget: &budget)
        }
        return out
    }

    /// Iteratively checks definitional equality (β/ζ/δ/ι/proj, universe equivalence, η, and proof irrelevance).
    public mutating func isDefEq(_ lhsID: Int, _ rhsID: Int) throws(LeanError) -> Bool {
        var worklist: [(Int, Int)] = [(lhsID, rhsID)]
        while let (rawA, rawB) = worklist.popLast() {
            do {
                try budget.consumeSteps(operation: "LeanChecker.isDefEq")
                try budget.checkDepth(worklist.count, operation: "LeanChecker.isDefEq")
            } catch { throw .limit(error) }
            if rawA == rawB { continue }
            let a = try whnf(rawA)
            let b = try whnf(rawB)
            if a == b { continue }
            if try samePropType(a, b, worklist: &worklist) { continue }
            if try !stepDefEq(a, b, worklist: &worklist) { return false }
        }
        return true
    }

    /// Acyclic proof-irrelevance check: if both `a` and `b` are directly typed as proofs of a `Prop`
    /// (local `fvar` or declared theorem/axiom inhabiting a `Prop`), equate their types instead of values.
    private mutating func samePropType(_ a: Int, _ b: Int, worklist: inout [(Int, Int)]) throws(LeanError) -> Bool {
        guard let typeA = try directKnownType(a), let typeB = try directKnownType(b) else { return false }
        guard try isSyntacticProp(typeA), try isSyntacticProp(typeB) else { return false }
        worklist.append((typeA, typeB))
        return true
    }

    private mutating func directKnownType(_ id: Int) throws(LeanError) -> Int? {
        switch try env.expr(id) {
            case .fvar(_, _, let type): return type
            case .const(let name, let lvls):
                guard let decl = env.declarations[name], decl.levelParams.count == lvls.count else { return nil }
                return try instantiateDecl(decl.type, params: decl.levelParams, levels: lvls)
            default: return nil
        }
    }

    private func isSyntacticProp(_ typeID: Int) throws(LeanError) -> Bool {
        switch try env.expr(typeID) {
            case .fvar(_, _, let metaType):
                if case .sort(let lvl) = try env.expr(metaType) { return lvl == 0 }
                return false
            case .const(let name, _):
                guard let decl = env.declarations[name] else { return false }
                if case .sort(let lvl) = try env.expr(decl.type) { return lvl == 0 }
                return false
            default:
                return false
        }
    }

    private mutating func stepDefEq(_ a: Int, _ b: Int, worklist: inout [(Int, Int)]) throws(LeanError) -> Bool {
        switch (try env.expr(a), try env.expr(b)) {
            case (.bvar(let i), .bvar(let j)): return i == j
            case (.fvar(let i, _, _), .fvar(let j, _, _)): return i == j
            case (.sort(let u), .sort(let v)): return try env.isLevelEquiv(u, v, budget: &budget)
            case (.const(let n1, let l1), .const(let n2, let l2)):
                guard n1 == n2, l1.count == l2.count else { return false }
                for (u, v) in zip(l1, l2) where try !env.isLevelEquiv(u, v, budget: &budget) {
                    return false
                }
                return true
            case (.app(let f1, let a1), .app(let f2, let a2)):
                worklist.append((a1, a2))
                worklist.append((f1, f2))
                return true
            case (.proj(let t1, let i1, let s1), .proj(let t2, let i2, let s2)):
                guard t1 == t2, i1 == i2 else { return false }
                worklist.append((s1, s2))
                return true
            case (.lam(let name, let d1, let b1, _), .lam(_, let d2, let b2, _)),
                (.forallE(let name, let d1, let b1, _), .forallE(_, let d2, let b2, _)):
                let fvar = try env.freshFVar(name: name, type: d1, budget: &budget)
                worklist.append(
                    (
                        try env.instantiate(b1, with: fvar, budget: &budget),
                        try env.instantiate(b2, with: fvar, budget: &budget)
                    )
                )
                worklist.append((d1, d2))
                return true
            case (.lam(let name, let dom, let body, _), _):
                let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
                worklist.append(
                    (
                        try env.instantiate(body, with: fvar, budget: &budget),
                        try env.internExpr(.app(fn: b, arg: fvar), budget: &budget)
                    )
                )
                return true
            case (_, .lam(let name, let dom, let body, _)):
                let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
                worklist.append(
                    (
                        try env.internExpr(.app(fn: a, arg: fvar), budget: &budget),
                        try env.instantiate(body, with: fvar, budget: &budget)
                    )
                )
                return true
            case (.litNat(let n1), .litNat(let n2)): return n1 == n2
            case (.litStr(let s1), .litStr(let s2)): return s1 == s2
            default: return false
        }
    }
}
