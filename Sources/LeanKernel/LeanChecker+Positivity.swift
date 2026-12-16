internal import FormalSupport

extension LeanChecker {
    enum PositivityTarget {
        case constNames(Set<String>)
        case fvarID(Int)
    }

    /// Iteratively verifies strict positivity of `target` in `fieldType`, including verifying that
    /// any outer nested inductive uses its parameter strictly positively across all constructors (L1, RT-LK4).
    mutating func checkStrictPositivity(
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
            guard case .inductive(let indInfo) = env.declaration(indName), paramIndex < indInfo.numParams else {
                throw .typeMismatch(
                    declaration: ctorName,
                    detail: "nested inductive `\(indName)` parameter #\(paramIndex) is not strictly positive"
                )
            }
            for outerCtorName in indInfo.constructors {
                guard case .constructor(let outerCtor) = env.declaration(outerCtorName) else {
                    throw .unknownConstant(outerCtorName)
                }
                var cur = outerCtor.type
                var paramFVar = -1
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
                case .inductive(let outerInd) = env.declaration(outerName)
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
            case (.constNames(let names), .const(let headName, _)):
                return names.contains(where: { leanExactStringEquals($0, headName) })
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
                    if case .constNames(let targetNames) = target,
                        targetNames.contains(where: { leanExactStringEquals($0, constName) })
                    {
                        return true
                    }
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
