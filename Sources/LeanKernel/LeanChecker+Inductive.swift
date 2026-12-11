internal import FormalSupport

extension LeanChecker {
    /// Validates an inductive declaration's constructors (membership, parameter count, return head,
    /// and strict positivity — rejecting negative-occurrence paradoxes such as `(Bad → False) → Bad`).
    mutating func validateInductive(_ info: LeanDeclaration.InductiveInfo) throws(LeanError) {
        for ctorName in info.constructors {
            guard case .constructor(let ctorInfo) = env.declarations[ctorName] else {
                throw .unknownConstant(ctorName)
            }
            guard ctorInfo.inductiveName == info.name, ctorInfo.numParams == info.numParams else {
                throw .typeMismatch(
                    declaration: info.name,
                    detail: "constructor `\(ctorName)` metadata does not match inductive `\(info.name)`"
                )
            }
            try validateConstructorType(ctorInfo, inductiveName: info.name)
        }
    }

    /// Validates a recursor's reduction rules, constructor coverage, and Prop large-elimination soundness.
    mutating func validateRecursor(_ info: LeanDeclaration.RecursorInfo) throws(LeanError) {
        let isPrimaryRec = info.name == "\(info.inductiveName).rec"
        if isPrimaryRec, case .inductive(let indInfo) = env.declarations[info.inductiveName] {
            guard info.rules.count == indInfo.constructors.count else {
                throw .typeMismatch(
                    declaration: info.name,
                    detail:
                        "recursor `\(info.name)` rule count (\(info.rules.count)) does not match constructors (\(indInfo.constructors.count))"
                )
            }
            try validateLargeElimination(recursor: info, inductive: indInfo)
        }
        for (ctorName, ruleRHS) in info.rules {
            guard case .constructor(let ctorInfo) = env.declarations[ctorName] else {
                throw .unknownConstant(ctorName)
            }
            if isPrimaryRec && ctorInfo.inductiveName != info.inductiveName {
                throw .typeMismatch(
                    declaration: info.name,
                    detail: "recursor rule constructor `\(ctorName)` does not belong to `\(info.inductiveName)`"
                )
            }
            _ = try inferType(ruleRHS)
        }
    }

    /// Enforces Lean 4's Prop large-elimination soundness rule: a `Prop` inductive may eliminate into
    /// a non-`Prop` motive universe only if it has 0 constructors or 1 constructor whose non-`Prop` fields
    /// are constrained by the inductive's return indices (subsingleton elimination).
    private mutating func validateLargeElimination(
        recursor: LeanDeclaration.RecursorInfo,
        inductive: LeanDeclaration.InductiveInfo
    ) throws(LeanError) {
        guard try isInductiveInProp(inductive) else { return }
        guard try recursorEliminatesOutOfProp(recursor, inductive: inductive) else { return }
        if inductive.constructors.isEmpty { return }
        guard inductive.constructors.count == 1,
            let ctorName = inductive.constructors.first,
            case .constructor(let ctorInfo) = env.declarations[ctorName]
        else {
            throw .typeMismatch(
                declaration: recursor.name,
                detail: "unsound large elimination from multi-constructor Prop inductive `\(inductive.name)`"
            )
        }
        guard try constructorIsSubsingleton(ctorInfo) else {
            throw .typeMismatch(
                declaration: recursor.name,
                detail: "unsound large elimination from Prop inductive `\(inductive.name)` with non-Prop field"
            )
        }
    }

    private mutating func isInductiveInProp(_ ind: LeanDeclaration.InductiveInfo) throws(LeanError) -> Bool {
        var cur = ind.type
        while case .forallE(let name, let dom, let body, _) = try env.expr(try whnf(cur)) {
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        guard case .sort(let lvl) = try env.expr(try whnf(cur)) else { return false }
        return try env.isLevelEquiv(lvl, 0, budget: &budget)
    }

    private mutating func recursorEliminatesOutOfProp(
        _ rec: LeanDeclaration.RecursorInfo,
        inductive: LeanDeclaration.InductiveInfo
    ) throws(LeanError) -> Bool {
        if rec.levelParams.count > inductive.levelParams.count { return true }
        var cur = rec.type
        for _ in 0 ..< rec.numParams {
            guard case .forallE(let name, let dom, let body, _) = try env.expr(try whnf(cur)) else { return false }
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        guard case .forallE(_, var motiveType, _, _) = try env.expr(try whnf(cur)) else { return false }
        while case .forallE(let name, let dom, let body, _) = try env.expr(try whnf(motiveType)) {
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            motiveType = try env.instantiate(body, with: fvar, budget: &budget)
        }
        guard case .sort(let motiveLvl) = try env.expr(try whnf(motiveType)) else { return false }
        return !(try env.isLevelEquiv(motiveLvl, 0, budget: &budget))
    }

    private mutating func constructorIsSubsingleton(_ ctor: LeanDeclaration.ConstructorInfo) throws(LeanError) -> Bool {
        var cur = ctor.type
        for _ in 0 ..< ctor.numParams {
            guard case .forallE(let name, let dom, let body, _) = try env.expr(try whnf(cur)) else { return false }
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        var nonPropFieldFVars: [Int] = []
        for _ in 0 ..< ctor.numFields {
            guard case .forallE(let name, let dom, let body, _) = try env.expr(try whnf(cur)) else { return false }
            let domSort = try whnf(try inferType(dom))
            let isPropField: Bool
            if case .sort(let lvl) = try env.expr(domSort) {
                isPropField = try env.isLevelEquiv(lvl, 0, budget: &budget)
            } else {
                isPropField = false
            }
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            if !isPropField { nonPropFieldFVars.append(fvar) }
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        if nonPropFieldFVars.isEmpty { return true }
        let (_, retArgs) = try collectAppSpine(try whnf(cur))
        let indexArgs = Set(retArgs.dropFirst(ctor.numParams))
        return nonPropFieldFVars.allSatisfy { indexArgs.contains($0) }
    }

    private mutating func validateConstructorType(
        _ ctor: LeanDeclaration.ConstructorInfo,
        inductiveName: String
    ) throws(LeanError) {
        var cur = ctor.type
        var peeledParams = 0
        while peeledParams < ctor.numParams {
            let reduced = try whnf(cur)
            guard case .forallE(let name, let domain, let body, _) = try env.expr(reduced) else {
                throw .typeMismatch(
                    declaration: ctor.name,
                    detail: "constructor `\(ctor.name)` has fewer parameter binders than `numParams`"
                )
            }
            let fvar = try env.freshFVar(name: name, type: domain, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
            peeledParams += 1
        }

        var fieldsSeen = 0
        while true {
            let reduced = try whnf(cur)
            guard case .forallE(let name, let domain, let body, _) = try env.expr(reduced) else {
                cur = reduced
                break
            }
            try checkStrictPositivity(domain, targetInductive: inductiveName, ctorName: ctor.name)
            let fvar = try env.freshFVar(name: name, type: domain, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
            fieldsSeen += 1
        }
        guard fieldsSeen == ctor.numFields else {
            throw .typeMismatch(
                declaration: ctor.name,
                detail: "constructor `\(ctor.name)` field count mismatch"
            )
        }

        let (retHead, _) = try collectAppSpine(cur)
        guard case .const(let retName, _) = try env.expr(retHead), retName == inductiveName else {
            throw .typeMismatch(
                declaration: ctor.name,
                detail: "constructor `\(ctor.name)` does not return `\(inductiveName)`"
            )
        }
    }

    /// Iteratively checks that `targetInductive` never occurs in a negative position (to the left of
    /// an arrow inside a constructor argument type).
    private mutating func checkStrictPositivity(
        _ fieldType: Int,
        targetInductive: String,
        ctorName: String
    ) throws(LeanError) {
        var cur = fieldType
        while true {
            do { try budget.consumeSteps(operation: "LeanChecker.checkStrictPositivity") } catch { throw .limit(error) }
            let reduced = try whnf(cur)
            guard case .forallE(let name, let domain, let body, _) = try env.expr(reduced) else {
                return
            }
            if try containsConst(domain, name: targetInductive) {
                throw .typeMismatch(
                    declaration: ctorName,
                    detail: "negative occurrence of inductive `\(targetInductive)` in constructor `\(ctorName)`"
                )
            }
            let fvar = try env.freshFVar(name: name, type: domain, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
    }

    /// Iteratively checks whether `exprID` syntactically mentions constant `name`.
    private mutating func containsConst(_ exprID: Int, name: String) throws(LeanError) -> Bool {
        var stack = [exprID]
        var visited: Set<Int> = []
        while let id = stack.popLast() {
            if !visited.insert(id).inserted { continue }
            do { try budget.consumeSteps(operation: "LeanChecker.containsConst") } catch { throw .limit(error) }
            switch try env.expr(id) {
                case .const(let constName, _):
                    if constName == name { return true }
                case .app(let fn, let arg):
                    stack.append(fn)
                    stack.append(arg)
                case .lam(_, let domain, let body, _), .forallE(_, let domain, let body, _):
                    stack.append(domain)
                    stack.append(body)
                case .letE(_, let type, let value, let body):
                    stack.append(type)
                    stack.append(value)
                    stack.append(body)
                case .proj(_, _, let structExpr):
                    stack.append(structExpr)
                case .bvar, .fvar, .sort, .litNat, .litStr:
                    break
            }
        }
        return false
    }
}
