internal import FormalSupport

extension LeanChecker {
    /// Structural check (zero `whnf`/`isDefEq` recursion!) that `Nat` is the canonical inductive
    /// `inductive Nat : Type 0 | zero : Nat | succ : Nat → Nat` (Report #12 `n1`, `n2`, `x10`).
    func isCanonicalNatStructural() throws(LeanError) -> Bool {
        guard case .inductive(let natInd) = env.declarations["Nat"],
            natInd.levelParams.isEmpty, natInd.numParams == 0, natInd.numIndices == 0,
            natInd.constructors == ["Nat.zero", "Nat.succ"],
            case .constructor(let zeroCtor) = env.declarations["Nat.zero"],
            zeroCtor.inductiveName == "Nat", zeroCtor.levelParams.isEmpty,
            zeroCtor.numParams == 0, zeroCtor.numFields == 0, zeroCtor.ctorIndex == 0,
            case .constructor(let succCtor) = env.declarations["Nat.succ"],
            succCtor.inductiveName == "Nat", succCtor.levelParams.isEmpty,
            succCtor.numParams == 0, succCtor.numFields == 1, succCtor.ctorIndex == 1
        else { return false }
        guard case .sort(let indLvl) = try env.expr(natInd.type),
            case .succ(let innerLvl) = try env.level(indLvl),
            case .zero = try env.level(innerLvl)
        else { return false }
        guard case .const("Nat", let zLvls) = try env.expr(zeroCtor.type), zLvls.isEmpty else { return false }
        guard case .forallE(_, let dom, let body, _) = try env.expr(succCtor.type),
            case .const("Nat", let dLvls) = try env.expr(dom), dLvls.isEmpty,
            case .const("Nat", let bLvls) = try env.expr(body), bLvls.isEmpty
        else { return false }
        return true
    }

    mutating func validateCanonicalNat() throws(LeanError) {
        if natCanonicalValidated { return }
        guard try isCanonicalNatStructural() else {
            throw .typeMismatch(declaration: "Nat", detail: "forged or non-canonical Nat inductive declaration")
        }
        natCanonicalValidated = true
    }

    /// Structural check (zero `whnf`/`inferType` recursion!) that `String` is a legitimate `Type 0`
    /// inductive whose sole constructor's fields live in `Type` (`n4`, `q3`).
    mutating func validateCanonicalString() throws(LeanError) {
        if stringCanonicalValidated { return }
        guard case .inductive(let strInd) = env.declarations["String"],
            strInd.levelParams.isEmpty, strInd.numParams == 0, strInd.numIndices == 0,
            strInd.constructors.count == 1,
            let ctorName = strInd.constructors.first,
            case .constructor(let ctorInfo) = env.declarations[ctorName],
            ctorInfo.inductiveName == "String", ctorInfo.levelParams.isEmpty,
            ctorInfo.numParams == 0, ctorInfo.ctorIndex == 0,
            case .sort(let indLvl) = try env.expr(strInd.type),
            case .succ(let innerLvl) = try env.level(indLvl),
            case .zero = try env.level(innerLvl)
        else {
            throw .typeMismatch(declaration: "String", detail: "forged or non-canonical String inductive declaration")
        }
        var cur = ctorInfo.type
        for _ in 0 ..< ctorInfo.numFields {
            guard case .forallE(_, let dom, let body, _) = try env.expr(cur) else {
                throw .typeMismatch(declaration: "String", detail: "malformed String constructor `\(ctorName)`")
            }
            guard try isStructuralType0Expr(dom) else {
                throw .typeMismatch(
                    declaration: "String",
                    detail: "String constructor `\(ctorName)` has non-Type / Prop field (forged String)"
                )
            }
            cur = body
        }
        stringCanonicalValidated = true
    }

    private func isStructuralType0Expr(_ exprID: Int) throws(LeanError) -> Bool {
        var cur = exprID
        var steps = 0
        while case .app(let fn, _) = try env.expr(cur), steps < 32 {
            cur = fn
            steps += 1
        }
        guard case .const(let headName, _) = try env.expr(cur),
            case .inductive(let headInd) = env.declarations[headName]
        else { return false }
        var tCur = headInd.type
        var tSteps = 0
        while case .forallE(_, _, let body, _) = try env.expr(tCur), tSteps < 32 {
            tCur = body
            tSteps += 1
        }
        guard case .sort(let lvl) = try env.expr(tCur) else { return false }
        if case .succ = try env.level(lvl) { return true }
        return false
    }

    /// Pre-verifies a binary `Nat.*` declaration at admission time (outside `whnf`, zero call-graph
    /// cycle!) so `stepConstWhnf` only performs an O(1) lookup (`natOpAccelCache`) (Report #15 §3).
    mutating func registerNatOpIfCanonical(_ name: String, decl: LeanDeclaration) throws(LeanError) {
        guard Self.isBinaryNatOp(name) else { return }
        guard try isCanonicalNatStructural() else {
            natOpAccelCache[name] = false
            return
        }
        switch decl {
            case .axiom(_, let params, _):
                natOpAccelCache[name] = params.isEmpty
            case .definition(_, let params, _, _):
                guard params.isEmpty else {
                    natOpAccelCache[name] = false
                    return
                }
                natOpAccelCache[name] = false
                natOpAccelCache[name] = try verifyNatOpDefinitionMatches(name)
            default:
                natOpAccelCache[name] = false
        }
    }

    func canAccelerateNatOp(_ name: String) throws(LeanError) -> Bool {
        if let cached = natOpAccelCache[name] { return cached }
        guard case .axiom(_, let params, _) = env.declarations[name], params.isEmpty else { return false }
        return try isCanonicalNatStructural()
    }

    private mutating func verifyNatOpDefinitionMatches(_ name: String) throws(LeanError) -> Bool {
        let probes: [(UInt64, UInt64)] = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (1, 2), (2, 3), (3, 2)]
        let opConst = try env.internExpr(.const(name: name, levels: []), budget: &budget)
        for (a, b) in probes {
            guard let expected = try evalBinaryNatOp(name, lhs: BigNat(a), rhs: BigNat(b)) else { return false }
            let app = try env.internExpr(
                .app(
                    fn: try env.internExpr(.app(fn: opConst, arg: try makePeanoNat(a)), budget: &budget),
                    arg: try makePeanoNat(b)
                ),
                budget: &budget
            )
            if !(try isDefEq(try whnf(app), expected)) { return false }
        }
        return true
    }

    private mutating func makePeanoNat(_ value: UInt64) throws(LeanError) -> Int {
        var acc = try env.internExpr(.const(name: "Nat.zero", levels: []), budget: &budget)
        let succ = try env.internExpr(.const(name: "Nat.succ", levels: []), budget: &budget)
        for _ in 0 ..< value { acc = try env.internExpr(.app(fn: succ, arg: acc), budget: &budget) }
        return acc
    }
}
