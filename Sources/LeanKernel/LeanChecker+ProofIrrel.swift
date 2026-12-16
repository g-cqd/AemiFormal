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

    /// Zero-field single-constructor structure η-equality (`is_def_eq_unit_like`, e.g. `PUnit.ext : x = y := rfl`):
    /// any two terms inhabiting a 0-field, 1-constructor, non-indexed structure are definitionally equal.
    mutating func tryUnitLikeEta(_ a: Int, _ b: Int, worklist: inout [(Int, Int)]) throws(LeanError) -> Bool {
        guard let typeA = try quickType(a), let typeB = try quickType(b) else { return false }
        let redA = try whnf(typeA)
        let (headA, _) = try collectAppSpine(redA)
        guard case .const(let indName, _) = try env.expr(headA),
            case .inductive(let indInfo) = env.declaration(indName),
            indInfo.constructors.count == 1,
            indInfo.numIndices == 0,
            let ctorName = indInfo.constructors.first,
            case .constructor(let ctorInfo) = env.declaration(ctorName),
            ctorInfo.numFields == 0
        else { return false }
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
            case .constructor(let ctorInfo) = env.declaration(ctorName),
            case .inductive(let indInfo) = env.declaration(ctorInfo.inductiveName),
            indInfo.constructors.count == 1,
            indInfo.numIndices == 0,
            args.count == ctorInfo.numParams + ctorInfo.numFields
        else { return false }

        let (otherHead, _) = try collectAppSpine(other)
        if case .const(let otherName, _) = try env.expr(otherHead), leanExactStringEquals(otherName, ctorName) {
            return false
        }

        guard let otherType = try quickType(other) else { return false }
        let reducedType = try whnf(otherType)
        let (tyHead, _) = try collectAppSpine(reducedType)
        guard case .const(let tyName, _) = try env.expr(tyHead), leanExactStringEquals(tyName, indInfo.name) else {
            return false
        }

        for i in 0 ..< ctorInfo.numFields {
            let projected = try env.internExpr(
                .proj(typeName: indInfo.name, index: i, structExpr: other),
                budget: &budget
            )
            worklist.append((args[ctorInfo.numParams + i], projected))
        }
        return true
    }

    private struct ProjStep {
        let typeName: String
        let fieldIndex: Int
        let structExpr: Int
        let args: [Int]
    }

    /// Non-recursive, best-effort type lookup for `.fvar`, `.const`, `.app` spines, and nested `.proj` chains.
    mutating func quickType(_ id: Int) throws(LeanError) -> Int? {
        var projChain: [ProjStep] = []
        var cur = id
        var outerArgs: [Int] = []
        while true {
            let (head, args) = try collectAppSpine(cur)
            if case .proj(let typeName, let fieldIdx, let structExpr) = try env.expr(head) {
                projChain.append(ProjStep(typeName: typeName, fieldIndex: fieldIdx, structExpr: structExpr, args: args))
                cur = structExpr
                if projChain.count > 16 { return nil }
                continue
            }
            outerArgs = args
            cur = head
            break
        }
        var curType: Int
        switch try env.expr(cur) {
            case .fvar(_, _, let type):
                curType = type
            case .const(let name, let lvls):
                guard let decl = env.declaration(name), decl.levelParams.count == lvls.count else { return nil }
                curType = try instantiateDecl(decl.type, params: decl.levelParams, levels: lvls)
            default:
                return nil
        }
        for arg in outerArgs {
            let reduced = try whnf(curType)
            guard case .forallE(_, _, let body, _) = try env.expr(reduced) else { return nil }
            curType = try env.instantiate(body, with: arg, budget: &budget)
        }
        for step in projChain.reversed() {
            guard
                let resolved = try? resolveProjField(
                    typeName: step.typeName,
                    fieldIndex: step.fieldIndex,
                    structExpr: step.structExpr,
                    structType: curType
                )
            else { return nil }
            curType = resolved.fieldDomain
            for arg in step.args {
                let reduced = try whnf(curType)
                guard case .forallE(_, _, let body, _) = try env.expr(reduced) else { return nil }
                curType = try env.instantiate(body, with: arg, budget: &budget)
            }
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
                guard let decl = env.declaration(name), decl.levelParams.count == lvls.count else { return nil }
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
