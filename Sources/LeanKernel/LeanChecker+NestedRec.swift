internal import FormalSupport

extension LeanChecker {
    /// Fully validates a multi-motive nested/mutual recursor's motives, minor premises, major
    /// premise, return type, and every reduction rule RHS (closing Report #17 `r8` & `r9`!).
    mutating func validateNestedRecursorShape(_ rec: LeanDeclaration.RecursorInfo) throws(LeanError) {
        var cur = rec.type
        let paramFVars = try peelBinders(&cur, count: rec.numParams, recName: rec.name, label: "param")
        let motiveFVars = try peelMotiveBinders(&cur, count: rec.numMotives, recName: rec.name)
        let motiveSet = Set(motiveFVars)
        let minorFVars = try peelMinorBinders(&cur, count: rec.numMinors, motives: motiveSet, recName: rec.name)
        _ = try peelBinders(&cur, count: rec.numIndices, recName: rec.name, label: "index")
        guard case .forallE(let majN, let majDom, let retBody, _) = try whnfExpr(cur) else {
            throw .typeMismatch(declaration: rec.name, detail: "nested recursor `\(rec.name)` missing major premise")
        }
        let majFV = try env.freshFVar(name: majN, type: majDom, budget: &budget)
        let retType = try env.instantiate(retBody, with: majFV, budget: &budget)
        let reducedRet = try whnf(retType)
        let (retHead, _) = try collectAppSpine(reducedRet)
        guard motiveSet.contains(retHead) else {
            throw .typeMismatch(
                declaration: rec.name,
                detail: "nested recursor `\(rec.name)` return type is not headed by a motive binder"
            )
        }
        try validateNestedRecursorRules(
            rec,
            prefixFVars: paramFVars + motiveFVars + minorFVars,
            minorSet: Set(minorFVars),
            retHead: retHead
        )
    }

    private mutating func peelBinders(_ cur: inout Int, count: Int, recName: String, label: String) throws(LeanError)
        -> [Int]
    {
        var out: [Int] = []
        for idx in 0 ..< count {
            guard case .forallE(let n, let d, let b, _) = try whnfExpr(cur) else {
                throw .typeMismatch(
                    declaration: recName,
                    detail: "nested recursor `\(recName)` missing \(label) #\(idx)"
                )
            }
            let fv = try env.freshFVar(name: n, type: d, budget: &budget)
            out.append(fv)
            cur = try env.instantiate(b, with: fv, budget: &budget)
        }
        return out
    }

    private mutating func peelMotiveBinders(_ cur: inout Int, count: Int, recName: String) throws(LeanError) -> [Int] {
        var out: [Int] = []
        for idx in 0 ..< count {
            guard case .forallE(let n, let d, let b, _) = try whnfExpr(cur) else {
                throw .typeMismatch(declaration: recName, detail: "nested recursor `\(recName)` missing motive #\(idx)")
            }
            var mCur = d
            while case .forallE(let mn, let md, let mb, _) = try whnfExpr(mCur) {
                mCur = try env.instantiate(
                    mb,
                    with: try env.freshFVar(name: mn, type: md, budget: &budget),
                    budget: &budget
                )
            }
            guard case .sort = try whnfExpr(mCur) else {
                throw .typeMismatch(
                    declaration: recName,
                    detail: "nested recursor `\(recName)` motive #\(idx) not a Sort"
                )
            }
            let fv = try env.freshFVar(name: n, type: d, budget: &budget)
            out.append(fv)
            cur = try env.instantiate(b, with: fv, budget: &budget)
        }
        return out
    }

    private mutating func peelMinorBinders(
        _ cur: inout Int,
        count: Int,
        motives: Set<Int>,
        recName: String
    ) throws(LeanError) -> [Int] {
        var out: [Int] = []
        for idx in 0 ..< count {
            guard case .forallE(let n, let d, let b, _) = try whnfExpr(cur) else {
                throw .typeMismatch(declaration: recName, detail: "nested recursor `\(recName)` missing minor #\(idx)")
            }
            var minCur = d
            while case .forallE(let fn, let fd, let fb, _) = try whnfExpr(minCur) {
                minCur = try env.instantiate(
                    fb,
                    with: try env.freshFVar(name: fn, type: fd, budget: &budget),
                    budget: &budget
                )
            }
            let reducedMin = try whnf(minCur)
            let (minRetHead, _) = try collectAppSpine(reducedMin)
            guard motives.contains(minRetHead) else {
                throw .typeMismatch(
                    declaration: recName,
                    detail: "nested recursor `\(recName)` minor #\(idx) return type is not headed by a motive"
                )
            }
            let fv = try env.freshFVar(name: n, type: d, budget: &budget)
            out.append(fv)
            cur = try env.instantiate(b, with: fv, budget: &budget)
        }
        return out
    }

    private mutating func validateNestedRecursorRules(
        _ rec: LeanDeclaration.RecursorInfo,
        prefixFVars: [Int],
        minorSet: Set<Int>,
        retHead: Int
    ) throws(LeanError) {
        for (ctorName, ruleRHS) in rec.rules {
            guard case .constructor(let ctorInfo) = env.declarations[ctorName] else { throw .unknownConstant(ctorName) }
            _ = try inferType(ruleRHS)
            var rCur = ruleRHS
            for fv in prefixFVars {
                guard case .lam(_, _, let body, _) = try whnfExpr(rCur) else {
                    throw .typeMismatch(
                        declaration: rec.name,
                        detail: "nested recursor rule `\(ctorName)` missing prefix lam"
                    )
                }
                rCur = try env.instantiate(body, with: fv, budget: &budget)
            }
            for _ in 0 ..< ctorInfo.numFields {
                guard case .lam(let fn, let fd, let body, _) = try whnfExpr(rCur) else {
                    throw .typeMismatch(
                        declaration: rec.name,
                        detail: "nested recursor rule `\(ctorName)` missing field lam"
                    )
                }
                rCur = try env.instantiate(
                    body,
                    with: try env.freshFVar(name: fn, type: fd, budget: &budget),
                    budget: &budget
                )
            }
            let reducedBody = try whnf(rCur)
            let (bodyHead, _) = try collectAppSpine(reducedBody)
            guard minorSet.contains(bodyHead) else {
                throw .typeMismatch(
                    declaration: rec.name,
                    detail: "nested recursor rule `\(ctorName)` not minor-headed"
                )
            }
            let inferredBodyType = try inferType(rCur)
            let reducedBodyType = try whnf(inferredBodyType)
            let (bodyTypeHead, _) = try collectAppSpine(reducedBodyType)
            guard bodyTypeHead == retHead else {
                throw .typeMismatch(
                    declaration: rec.name,
                    detail: "nested recursor rule `\(ctorName)` return motive mismatch"
                )
            }
        }
    }

    mutating func inductiveHasNestedConstructorField(_ indInfo: LeanDeclaration.InductiveInfo) throws(LeanError) -> Bool
    {
        for ctorName in indInfo.constructors {
            guard case .constructor(let ctorInfo) = env.declarations[ctorName] else { continue }
            var cur = ctorInfo.type
            for _ in 0 ..< ctorInfo.numParams {
                guard case .forallE(let n, let d, let b, _) = try whnfExpr(cur) else { break }
                cur = try env.instantiate(
                    b,
                    with: try env.freshFVar(name: n, type: d, budget: &budget),
                    budget: &budget
                )
            }
            for _ in 0 ..< ctorInfo.numFields {
                guard case .forallE(let n, let dom, let b, _) = try whnfExpr(cur) else { break }
                var fCur = dom
                while case .forallE(let fn, let fd, let fb, _) = try whnfExpr(fCur) {
                    fCur = try env.instantiate(
                        fb,
                        with: try env.freshFVar(name: fn, type: fd, budget: &budget),
                        budget: &budget
                    )
                }
                let reducedField = try whnf(fCur)
                let (head, args) = try collectAppSpine(reducedField)
                if case .const(let outerName, _) = try env.expr(head), outerName != indInfo.name,
                    case .inductive = env.declarations[outerName],
                    args.contains(where: { (try? mentionsConst($0, name: indInfo.name)) == true })
                {
                    return true
                }
                cur = try env.instantiate(
                    b,
                    with: try env.freshFVar(name: n, type: dom, budget: &budget),
                    budget: &budget
                )
            }
        }
        return false
    }

    private func mentionsConst(_ root: Int, name target: String) throws(LeanError) -> Bool {
        var stack = [root]
        var visited: Set<Int> = []
        while let id = stack.popLast() {
            if !visited.insert(id).inserted { continue }
            switch try env.expr(id) {
                case .const(let n, _): if n == target { return true }
                case .app(let f, let a):
                    stack.append(f)
                    stack.append(a)
                case .lam(_, let d, let b, _), .forallE(_, let d, let b, _):
                    stack.append(d)
                    stack.append(b)
                case .letE(_, let t, let v, let b):
                    stack.append(t)
                    stack.append(v)
                    stack.append(b)
                case .proj(_, _, let s): stack.append(s)
                default: break
            }
        }
        return false
    }
}
