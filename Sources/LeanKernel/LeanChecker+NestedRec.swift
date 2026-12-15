internal import FormalSupport

extension LeanChecker {
    /// Ensures a multi-motive nested/mutual recursor's return type is headed by one of its motive
    /// binders (preventing forged multi-motive recursors returning `False` or `∀A:Prop, A`).
    mutating func validateNestedRecursorShape(_ rec: LeanDeclaration.RecursorInfo) throws(LeanError) {
        var cur = rec.type
        for _ in 0 ..< rec.numParams {
            guard case .forallE(let n, let d, let b, _) = try whnfExpr(cur) else {
                throw .typeMismatch(declaration: rec.name, detail: "nested recursor `\(rec.name)` missing param")
            }
            let fv = try env.freshFVar(name: n, type: d, budget: &budget)
            cur = try env.instantiate(b, with: fv, budget: &budget)
        }
        var motiveFVars: Set<Int> = []
        for _ in 0 ..< rec.numMotives {
            guard case .forallE(let n, let d, let b, _) = try whnfExpr(cur) else {
                throw .typeMismatch(declaration: rec.name, detail: "nested recursor `\(rec.name)` missing motive")
            }
            let fv = try env.freshFVar(name: n, type: d, budget: &budget)
            motiveFVars.insert(fv)
            cur = try env.instantiate(b, with: fv, budget: &budget)
        }
        for _ in 0 ..< (rec.numMinors + rec.numIndices + 1) {
            guard case .forallE(let n, let d, let b, _) = try whnfExpr(cur) else {
                throw .typeMismatch(declaration: rec.name, detail: "nested recursor `\(rec.name)` missing binder")
            }
            let fv = try env.freshFVar(name: n, type: d, budget: &budget)
            cur = try env.instantiate(b, with: fv, budget: &budget)
        }
        let (retHead, _) = try collectAppSpine(try whnf(cur))
        guard motiveFVars.contains(retHead) else {
            throw .typeMismatch(
                declaration: rec.name,
                detail: "nested recursor `\(rec.name)` return type is not headed by a motive binder"
            )
        }
    }

    /// Returns `true` iff any constructor of `indInfo` has a field that nests `indInfo.name`
    /// inside another inductive constructor application (e.g. `Array Syntax` in `Lean.Syntax`).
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
                let (head, args) = try collectAppSpine(try whnf(fCur))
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
