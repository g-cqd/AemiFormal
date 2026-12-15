internal import FormalSupport

extension LeanChecker {
    mutating func validateLargeElimination(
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

    /// Returns `true` iff the inductive's resulting universe CAN evaluate to `Prop` (`Sort 0`)
    /// under some universe parameter assignment (`!isLevelNonZero`, matching Lean 4 `is_not_zero`, RT3-LK1).
    private mutating func isInductiveInProp(_ ind: LeanDeclaration.InductiveInfo) throws(LeanError) -> Bool {
        var cur = ind.type
        while case .forallE(let name, let dom, let body, _) = try whnfExpr(cur) {
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        guard case .sort(let lvl) = try whnfExpr(cur) else { return false }
        return !(try env.isLevelNonZero(lvl, budget: &budget))
    }

    private mutating func recursorEliminatesOutOfProp(
        _ rec: LeanDeclaration.RecursorInfo,
        inductive: LeanDeclaration.InductiveInfo
    ) throws(LeanError) -> Bool {
        if rec.levelParams.count > inductive.levelParams.count { return true }
        var cur = rec.type
        for _ in 0 ..< rec.numParams {
            guard case .forallE(let name, let dom, let body, _) = try whnfExpr(cur) else { return false }
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        guard case .forallE(_, var motiveType, _, _) = try whnfExpr(cur) else { return false }
        while case .forallE(let name, let dom, let body, _) = try whnfExpr(motiveType) {
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            motiveType = try env.instantiate(body, with: fvar, budget: &budget)
        }
        guard case .sort(let motiveLvl) = try whnfExpr(motiveType) else { return false }
        return !(try env.isLevelEquiv(motiveLvl, 0, budget: &budget))
    }

    private mutating func constructorIsSubsingleton(_ ctor: LeanDeclaration.ConstructorInfo) throws(LeanError) -> Bool {
        var cur = ctor.type
        for _ in 0 ..< ctor.numParams {
            guard case .forallE(let name, let dom, let body, _) = try whnfExpr(cur) else { return false }
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        var nonPropFieldFVars: [Int] = []
        for _ in 0 ..< ctor.numFields {
            guard case .forallE(let name, let dom, let body, _) = try whnfExpr(cur) else { return false }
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
        let reducedRet = try whnf(cur)
        let (_, retArgs) = try collectAppSpine(reducedRet)
        let indexArgs = Set(retArgs.dropFirst(ctor.numParams))
        return nonPropFieldFVars.allSatisfy { indexArgs.contains($0) }
    }

    // swiftlint:disable:next function_parameter_count
    mutating func validateMotiveDomain(
        _ motiveType: Int,
        inductive: LeanDeclaration.InductiveInfo,
        indLevels: [Int],
        paramFVars: [Int],
        indIndexType: Int,
        recName: String
    ) throws(LeanError) -> Bool {
        var cur = motiveType
        var idxCur = indIndexType
        var indexFVars: [Int] = []
        for idx in 0 ..< inductive.numIndices {
            guard case .forallE(let name, let dom, let body, _) = try whnfExpr(cur),
                case .forallE(_, let expDom, let nextIdx, _) = try whnfExpr(idxCur)
            else {
                throw .typeMismatch(declaration: recName, detail: "recursor `\(recName)` motive missing index #\(idx)")
            }
            guard try isDefEq(dom, expDom) else {
                throw .typeMismatch(declaration: recName, detail: "recursor `\(recName)` motive index #\(idx) mismatch")
            }
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            indexFVars.append(fvar)
            cur = try env.instantiate(body, with: fvar, budget: &budget)
            idxCur = try env.instantiate(nextIdx, with: fvar, budget: &budget)
        }
        if case .sort = try whnfExpr(cur) { return false }
        guard case .forallE(let name, let dom, let body, _) = try whnfExpr(cur) else {
            throw .typeMismatch(declaration: recName, detail: "recursor `\(recName)` motive does not return a Sort")
        }
        let expectedMajor = try applyArgs(
            try env.internExpr(.const(name: inductive.name, levels: indLevels), budget: &budget),
            args: paramFVars + indexFVars
        )
        guard try isDefEq(dom, expectedMajor) else {
            throw .typeMismatch(declaration: recName, detail: "recursor `\(recName)` motive major domain mismatch")
        }
        let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
        guard case .sort = try whnfExpr(try env.instantiate(body, with: fvar, budget: &budget)) else {
            throw .typeMismatch(declaration: recName, detail: "recursor `\(recName)` motive does not return a Sort")
        }
        return true
    }

    mutating func applyArgs(_ fn: Int, args: [Int]) throws(LeanError) -> Int {
        var acc = fn
        for arg in args {
            acc = try env.internExpr(.app(fn: acc, arg: arg), budget: &budget)
        }
        return acc
    }

    struct RecFieldBinder {
        let name: String
        let dom: Int
        let fvar: Int
        let info: LeanExpr.BinderInfo
    }

    mutating func extractRecursiveField(
        fieldFVar: Int,
        fieldDom: Int,
        inductive: LeanDeclaration.InductiveInfo
    ) throws(LeanError) -> (binders: [RecFieldBinder], idxArgs: [Int], appliedField: Int)? {
        var cur = fieldDom
        var binders: [RecFieldBinder] = []
        while case .forallE(let name, let dom, let body, let info) = try whnfExpr(cur) {
            let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
            binders.append(RecFieldBinder(name: name, dom: dom, fvar: fvar, info: info))
            cur = try env.instantiate(body, with: fvar, budget: &budget)
        }
        let (head, args) = try collectAppSpine(try whnf(cur))
        guard case .const(let headName, _) = try env.expr(head), headName == inductive.name,
            args.count == inductive.numParams + inductive.numIndices
        else { return nil }
        let idxArgs = Array(args.dropFirst(inductive.numParams))
        let appliedField = try applyArgs(fieldFVar, args: binders.map(\.fvar))
        return (binders, idxArgs, appliedField)
    }

    mutating func wrapRecBinders(
        _ body: Int,
        binders: [RecFieldBinder],
        asLambda: Bool
    ) throws(LeanError) -> Int {
        var out = body
        for binder in binders.reversed() {
            guard case .fvar(let fid, _, _) = try env.expr(binder.fvar) else { continue }
            let abstracted = try env.abstractFVar(out, fvarID: fid, budget: &budget)
            let expr: LeanExpr =
                asLambda
                ? .lam(name: binder.name, domain: binder.dom, body: abstracted, info: binder.info)
                : .forallE(name: binder.name, domain: binder.dom, body: abstracted, info: binder.info)
            out = try env.internExpr(expr, budget: &budget)
        }
        return out
    }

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
}
