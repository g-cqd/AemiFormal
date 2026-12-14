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

    /// Iteratively checks that `targetInductive` occurs strictly positively inside `fieldType`:
    /// never in the domain of any arrow, and never inside any argument of a non-inductive application
    /// or inside a nested type argument where `targetInductive` appears negatively (L1).
    private mutating func checkStrictPositivity(
        _ fieldType: Int,
        targetInductive: String,
        ctorName: String
    ) throws(LeanError) {
        var cur = fieldType
        while true {
            do { try budget.consumeSteps(operation: "LeanChecker.checkStrictPositivity") } catch { throw .limit(error) }
            let reduced = try whnf(cur)
            if case .forallE(let name, let domain, let body, _) = try env.expr(reduced) {
                if try containsConst(domain, name: targetInductive) {
                    throw .typeMismatch(
                        declaration: ctorName,
                        detail: "negative occurrence of inductive `\(targetInductive)` in constructor `\(ctorName)`"
                    )
                }
                let fvar = try env.freshFVar(name: name, type: domain, budget: &budget)
                cur = try env.instantiate(body, with: fvar, budget: &budget)
                continue
            }
            if try containsConst(reduced, name: targetInductive) {
                let (head, args) = try collectAppSpine(reduced)
                if case .const(let headName, _) = try env.expr(head), headName == targetInductive {
                    for arg in args where try containsConst(arg, name: targetInductive) {
                        throw .typeMismatch(
                            declaration: ctorName,
                            detail: "non-strictly-positive index occurrence of `\(targetInductive)` in `\(ctorName)`"
                        )
                    }
                    return
                }
                // Nested occurrence inside another type constructor (e.g. `List Bad` vs `Wrapper (Bad -> False)`):
                // recursively require every argument containing `targetInductive` to itself have no arrow/negative use.
                guard case .const(let outerName, _) = try env.expr(head),
                    case .inductive = env.declarations[outerName]
                else {
                    throw .typeMismatch(
                        declaration: ctorName,
                        detail: "non-strictly-positive occurrence of `\(targetInductive)` in `\(ctorName)`"
                    )
                }
                for arg in args where try containsConst(arg, name: targetInductive) {
                    try checkNestedPositiveArg(arg, targetInductive: targetInductive, ctorName: ctorName)
                }
            }
            return
        }
    }

    private mutating func checkNestedPositiveArg(
        _ argExpr: Int,
        targetInductive: String,
        ctorName: String
    ) throws(LeanError) {
        var stack: [Int] = [argExpr]
        var visited: Set<Int> = []
        while let cur = stack.popLast() {
            if !visited.insert(cur).inserted { continue }
            do { try budget.consumeSteps(operation: "LeanChecker.checkNestedPositive") } catch { throw .limit(error) }
            let reduced = try whnf(cur)
            if case .forallE = try env.expr(reduced) {
                throw .typeMismatch(
                    declaration: ctorName,
                    detail: "nested arrow occurrence of `\(targetInductive)` in constructor `\(ctorName)`"
                )
            }
            let (head, args) = try collectAppSpine(reduced)
            if case .const(let name, _) = try env.expr(head) {
                if name == targetInductive {
                    for sub in args where try containsConst(sub, name: targetInductive) {
                        throw .typeMismatch(
                            declaration: ctorName,
                            detail: "nested index occurrence of `\(targetInductive)` in `\(ctorName)`"
                        )
                    }
                    continue
                }
                if case .inductive = env.declarations[name] {
                    for sub in args where try containsConst(sub, name: targetInductive) {
                        stack.append(sub)
                    }
                    continue
                }
            }
            throw .typeMismatch(
                declaration: ctorName,
                detail: "unsupported nested occurrence of `\(targetInductive)` in constructor `\(ctorName)`"
            )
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
