internal import FormalSupport

extension LeanChecker {
    /// Acyclic proof-irrelevance check: equates types of `Prop`-inhabiting terms (including applications,
    /// constants, free variables, and projections) without calling `inferType` (ADR-0003).
    mutating func samePropType(_ a: Int, _ b: Int, worklist: inout [(Int, Int)]) throws(LeanError) -> Bool {
        guard let typeA = try quickType(a), let typeB = try quickType(b) else { return false }
        guard try isQuickProp(typeA), try isQuickProp(typeB) else { return false }
        worklist.append((typeA, typeB))
        return true
    }

    /// Structure η-conversion (`Ctor params f_0 ... f_{k-1} ≡ s` when `s` inhabits a single-constructor
    /// non-indexed structure and each `f_i ≡ s.i`), strictly acyclic without calling `inferType`.
    mutating func tryEtaStruct(
        _ ctorTerm: Int,
        _ other: Int,
        worklist: inout [(Int, Int)]
    ) throws(LeanError) -> Bool {
        let (head, args) = try collectAppSpine(ctorTerm)
        guard case .const(let ctorName, _) = try env.expr(head),
            case .constructor(let ctorInfo) = env.declarations[ctorName],
            case .inductive(let indInfo) = env.declarations[ctorInfo.inductiveName],
            indInfo.constructors.count == 1,
            indInfo.numIndices == 0,
            args.count == ctorInfo.numParams + ctorInfo.numFields
        else { return false }

        let (otherHead, _) = try collectAppSpine(other)
        if case .const(let otherName, _) = try env.expr(otherHead), otherName == ctorName { return false }

        guard let otherType = try quickType(other) else { return false }
        let reducedType = try whnf(otherType)
        let (tyHead, _) = try collectAppSpine(reducedType)
        guard case .const(let tyName, _) = try env.expr(tyHead), tyName == indInfo.name else { return false }

        for i in 0 ..< ctorInfo.numFields {
            let projected = try env.internExpr(
                .proj(typeName: indInfo.name, index: i, structExpr: other),
                budget: &budget
            )
            worklist.append((args[ctorInfo.numParams + i], projected))
        }
        return true
    }

    /// Non-recursive, best-effort type lookup for `.fvar`, `.const`, `.app` spines, and `.proj` terms.
    mutating func quickType(_ id: Int) throws(LeanError) -> Int? {
        let (head, args) = try collectAppSpine(id)
        var curType: Int
        switch try env.expr(head) {
            case .fvar(_, _, let type):
                curType = type
            case .const(let name, let lvls):
                guard let decl = env.declarations[name], decl.levelParams.count == lvls.count else { return nil }
                curType = try instantiateDecl(decl.type, params: decl.levelParams, levels: lvls)
            case .proj(let typeName, let fieldIdx, let structExpr):
                guard let sType = try quickAtomType(structExpr) else { return nil }
                guard
                    let resolved = try? resolveProjField(
                        typeName: typeName,
                        fieldIndex: fieldIdx,
                        structExpr: structExpr,
                        structType: sType
                    )
                else { return nil }
                curType = resolved.fieldDomain
            default:
                return nil
        }
        for arg in args {
            let reduced = try whnf(curType)
            guard case .forallE(_, _, let body, _) = try env.expr(reduced) else { return nil }
            curType = try env.instantiate(body, with: arg, budget: &budget)
        }
        return curType
    }

    private mutating func quickAtomType(_ id: Int) throws(LeanError) -> Int? {
        let (head, args) = try collectAppSpine(id)
        var curType: Int
        switch try env.expr(head) {
            case .fvar(_, _, let type):
                curType = type
            case .const(let name, let lvls):
                guard let decl = env.declarations[name], decl.levelParams.count == lvls.count else { return nil }
                curType = try instantiateDecl(decl.type, params: decl.levelParams, levels: lvls)
            default:
                return nil
        }
        for arg in args {
            let reduced = try whnf(curType)
            guard case .forallE(_, _, let body, _) = try env.expr(reduced) else { return nil }
            curType = try env.instantiate(body, with: arg, budget: &budget)
        }
        return curType
    }

    /// Checks whether `typeID` is a `Prop` (its type reduces to `Sort 0`), strictly non-recursively.
    mutating func isQuickProp(_ typeID: Int) throws(LeanError) -> Bool {
        let reduced = try whnf(typeID)
        switch try env.expr(reduced) {
            case .forallE(let name, let dom, let body, _):
                // A Pi type `(x : A) -> B` lives in `Prop` iff `B` lives in `Prop` (`imax u 0 == 0`).
                var cur = body
                var curDom = dom
                var curName = name
                var depth = 0
                while depth < 64 {
                    let fvar = try env.freshFVar(name: curName, type: curDom, budget: &budget)
                    let next = try whnf(try env.instantiate(cur, with: fvar, budget: &budget))
                    guard case .forallE(let n, let d, let b, _) = try env.expr(next) else {
                        return try isAtomSortZero(next)
                    }
                    curName = n
                    curDom = d
                    cur = b
                    depth += 1
                }
                return false
            default:
                return try isAtomSortZero(reduced)
        }
    }

    private mutating func isAtomSortZero(_ exprID: Int) throws(LeanError) -> Bool {
        guard let metaType = try quickAtomType(exprID) else { return false }
        let reducedMeta = try whnf(metaType)
        guard case .sort(let lvl) = try env.expr(reducedMeta) else { return false }
        return try env.isLevelEquiv(lvl, 0, budget: &budget)
    }
}
