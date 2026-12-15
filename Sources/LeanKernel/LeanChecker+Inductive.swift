internal import FormalSupport

extension LeanChecker {
    /// Validates an inductive declaration's constructors (membership, parameter count, return head,
    /// and strict positivity — rejecting direct, nested, and contravariant-wrapper paradoxes, L1 / RT-LK4).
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
            try checkStrictPositivity(domain, target: .constName(inductiveName), ctorName: ctor.name)
            let fvar = try env.freshFVar(name: name, type: domain, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
            fieldsSeen += 1
        }
        guard fieldsSeen == ctor.numFields else {
            throw .typeMismatch(declaration: ctor.name, detail: "constructor `\(ctor.name)` field count mismatch")
        }

        let (retHead, _) = try collectAppSpine(cur)
        guard case .const(let retName, _) = try env.expr(retHead), retName == inductiveName else {
            throw .typeMismatch(
                declaration: ctor.name,
                detail: "constructor `\(ctor.name)` does not return `\(inductiveName)`"
            )
        }
    }

    private enum PositivityTarget {
        case constName(String)
        case fvarID(Int)
    }

    /// Iteratively verifies strict positivity of `target` in `fieldType`, including verifying that
    /// any outer nested inductive uses its parameter strictly positively across all constructors (RT-LK4).
    private mutating func checkStrictPositivity(
        _ fieldType: Int,
        target: PositivityTarget,
        ctorName: String
    ) throws(LeanError) {
        var paramQueue: [(indName: String, paramIndex: Int)] = []
        var checkedParams: Set<String> = []
        try checkSingleFieldPositivity(fieldType, target: target, ctorName: ctorName, enqueueParams: &paramQueue)

        while let (indName, paramIndex) = paramQueue.popLast() {
            let key = "\(indName)#\(paramIndex)"
            if !checkedParams.insert(key).inserted { continue }
            do { try budget.consumeSteps(operation: "LeanChecker.nestedParamPositivity") } catch { throw .limit(error) }
            guard case .inductive(let indInfo) = env.declarations[indName], paramIndex < indInfo.numParams else {
                throw .typeMismatch(
                    declaration: ctorName,
                    detail: "nested inductive `\(indName)` parameter #\(paramIndex) is not strictly positive"
                )
            }
            for outerCtorName in indInfo.constructors {
                guard case .constructor(let outerCtor) = env.declarations[outerCtorName] else {
                    throw .unknownConstant(outerCtorName)
                }
                var cur = outerCtor.type
                var paramFVar: Int = -1
                for idx in 0 ..< outerCtor.numParams {
                    guard case .forallE(let name, let dom, let body, _) = try whnfExpr(cur) else {
                        throw .typeMismatch(declaration: ctorName, detail: "malformed nested inductive `\(indName)`")
                    }
                    let fv = try env.freshFVar(name: name, type: dom, budget: &budget)
                    if idx == paramIndex { paramFVar = fv }
                    cur = try env.instantiate(body, with: fv, budget: &budget)
                }
                for _ in 0 ..< outerCtor.numFields {
                    guard case .forallE(let name, let dom, let body, _) = try whnfExpr(cur) else {
                        throw .typeMismatch(declaration: ctorName, detail: "malformed nested inductive `\(indName)`")
                    }
                    try checkSingleFieldPositivity(
                        dom,
                        target: .fvarID(paramFVar),
                        ctorName: ctorName,
                        enqueueParams: &paramQueue
                    )
                    let fv = try env.freshFVar(name: name, type: dom, budget: &budget)
                    cur = try env.instantiate(body, with: fv, budget: &budget)
                }
            }
        }
    }

    private mutating func checkSingleFieldPositivity(
        _ fieldType: Int,
        target: PositivityTarget,
        ctorName: String,
        enqueueParams: inout [(indName: String, paramIndex: Int)]
    ) throws(LeanError) {
        var cur = fieldType
        while true {
            do { try budget.consumeSteps(operation: "LeanChecker.checkStrictPositivity") } catch { throw .limit(error) }
            let reduced = try whnf(cur)
            if case .forallE(let name, let domain, let body, _) = try env.expr(reduced) {
                if try mentions(domain, target: target) {
                    throw .typeMismatch(
                        declaration: ctorName,
                        detail: "negative occurrence in constructor `\(ctorName)`"
                    )
                }
                let fvar = try env.freshFVar(name: name, type: domain, budget: &budget)
                cur = try env.instantiate(body, with: fvar, budget: &budget)
                continue
            }
            if try mentions(reduced, target: target) {
                try checkNestedPositiveApp(reduced, target: target, ctorName: ctorName, enqueueParams: &enqueueParams)
            }
            return
        }
    }

    private mutating func checkNestedPositiveApp(
        _ root: Int,
        target: PositivityTarget,
        ctorName: String,
        enqueueParams: inout [(indName: String, paramIndex: Int)]
    ) throws(LeanError) {
        var stack: [Int] = [root]
        var visited: Set<Int> = []
        while let cur = stack.popLast() {
            if !visited.insert(cur).inserted { continue }
            do { try budget.consumeSteps(operation: "LeanChecker.checkNestedPositive") } catch { throw .limit(error) }
            let reduced = try whnf(cur)
            if case .forallE = try env.expr(reduced) {
                throw .typeMismatch(
                    declaration: ctorName,
                    detail: "nested arrow occurrence in constructor `\(ctorName)`"
                )
            }
            let (head, args) = try collectAppSpine(reduced)
            if try matchesHead(head, target: target) {
                for arg in args where try mentions(arg, target: target) {
                    throw .typeMismatch(
                        declaration: ctorName,
                        detail: "non-strictly-positive index occurrence in `\(ctorName)`"
                    )
                }
                continue
            }
            guard case .const(let outerName, _) = try env.expr(head),
                case .inductive(let outerInd) = env.declarations[outerName]
            else {
                throw .typeMismatch(
                    declaration: ctorName,
                    detail: "non-strictly-positive nested occurrence in `\(ctorName)`"
                )
            }
            for (idx, arg) in args.enumerated() where try mentions(arg, target: target) {
                guard idx < outerInd.numParams else {
                    throw .typeMismatch(
                        declaration: ctorName,
                        detail: "occurrence in index #\(idx) of nested inductive `\(outerName)` in `\(ctorName)`"
                    )
                }
                enqueueParams.append((outerName, idx))
                stack.append(arg)
            }
        }
    }

    private func matchesHead(_ exprID: Int, target: PositivityTarget) throws(LeanError) -> Bool {
        switch (target, try env.expr(exprID)) {
            case (.constName(let name), .const(let headName, _)): return name == headName
            case (.fvarID(let targetID), _): return exprID == targetID
            default: return false
        }
    }

    private mutating func mentions(_ exprID: Int, target: PositivityTarget) throws(LeanError) -> Bool {
        var stack = [exprID]
        var visited: Set<Int> = []
        while let id = stack.popLast() {
            if !visited.insert(id).inserted { continue }
            do { try budget.consumeSteps(operation: "LeanChecker.mentions") } catch { throw .limit(error) }
            if case .fvarID(let targetID) = target, id == targetID { return true }
            switch try env.expr(id) {
                case .const(let constName, _):
                    if case .constName(let targetName) = target, constName == targetName { return true }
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
