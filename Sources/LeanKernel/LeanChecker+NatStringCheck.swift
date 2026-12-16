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
        guard try isSortType0(natInd.type) else { return false }
        guard case .const("Nat", let zLvls) = try env.expr(zeroCtor.type), zLvls.isEmpty else { return false }
        guard case .forallE(_, let dom, let body, _) = try env.expr(succCtor.type),
            case .const("Nat", let dLvls) = try env.expr(dom), dLvls.isEmpty,
            case .const("Nat", let bLvls) = try env.expr(body), bLvls.isEmpty
        else { return false }
        return true
    }

    /// Structural check that `Bool` is the canonical inductive
    /// `inductive Bool : Type 0 | false : Bool | true : Bool` (for `Nat.ble` / `Nat.beq` acceleration).
    func isCanonicalBoolStructural() throws(LeanError) -> Bool {
        guard case .inductive(let boolInd) = env.declarations["Bool"],
            boolInd.levelParams.isEmpty, boolInd.numParams == 0, boolInd.numIndices == 0,
            boolInd.constructors == ["Bool.false", "Bool.true"],
            case .constructor(let falseCtor) = env.declarations["Bool.false"],
            falseCtor.inductiveName == "Bool", falseCtor.levelParams.isEmpty,
            falseCtor.numParams == 0, falseCtor.numFields == 0, falseCtor.ctorIndex == 0,
            case .constructor(let trueCtor) = env.declarations["Bool.true"],
            trueCtor.inductiveName == "Bool", trueCtor.levelParams.isEmpty,
            trueCtor.numParams == 0, trueCtor.numFields == 0, trueCtor.ctorIndex == 1
        else { return false }
        guard try isSortType0(boolInd.type) else { return false }
        guard case .const("Bool", let fLvls) = try env.expr(falseCtor.type), fLvls.isEmpty,
            case .const("Bool", let tLvls) = try env.expr(trueCtor.type), tLvls.isEmpty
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

    /// Strictly pins `String`, `List`, `Char`, and `Char.ofNat` to Lean 4's canonical string-literal
    /// representation (`String.mk : List.{0} Char → String` with canonical `List.nil`, `List.cons`,
    /// `Char : Type 0`, `Char.ofNat : Nat → Char`, and canonical `Nat` — closes Report #17 `q4` and
    /// Report #18 `q7` / `q8a` / `q8b` permanently!).
    mutating func validateCanonicalString() throws(LeanError) {
        if stringCanonicalValidated { return }
        guard try isCanonicalNatStructural(),
            try isCanonicalListStructural(),
            try isCanonicalCharStructural(),
            try isCanonicalStringDeclStructural()
        else {
            throw .typeMismatch(
                declaration: "String",
                detail: "forged or non-canonical String/List/Char declaration for string literal"
            )
        }
        stringCanonicalValidated = true
    }

    private func isSortType0(_ exprID: Int) throws(LeanError) -> Bool {
        guard case .sort(let lvl) = try env.expr(exprID),
            case .succ(let inner) = try env.level(lvl),
            case .zero = try env.level(inner)
        else { return false }
        return true
    }

    private func isCanonicalStringDeclStructural() throws(LeanError) -> Bool {
        guard case .inductive(let strInd) = env.declarations["String"],
            strInd.levelParams.isEmpty, strInd.numParams == 0, strInd.numIndices == 0,
            strInd.constructors == ["String.mk"],
            try isSortType0(strInd.type),
            case .constructor(let mkCtor) = env.declarations["String.mk"],
            mkCtor.inductiveName == "String", mkCtor.levelParams.isEmpty,
            mkCtor.numParams == 0, mkCtor.numFields == 1, mkCtor.ctorIndex == 0
        else { return false }
        // Exact constructor type: `List.{0} Char → String`.
        guard case .forallE(_, let dom, let ret, _) = try env.expr(mkCtor.type),
            case .const("String", let retLvls) = try env.expr(ret), retLvls.isEmpty,
            case .app(let listFn, let listArg) = try env.expr(dom),
            case .const("List", let listLvls) = try env.expr(listFn), listLvls.count == 1,
            case .zero = try env.level(listLvls[0]),
            case .const("Char", let charLvls) = try env.expr(listArg), charLvls.isEmpty
        else { return false }
        return true
    }

    private func isCanonicalListStructural() throws(LeanError) -> Bool {
        guard case .inductive(let listInd) = env.declarations["List"],
            listInd.levelParams.count == 1, listInd.numParams == 1, listInd.numIndices == 0,
            listInd.constructors == ["List.nil", "List.cons"],
            case .constructor(let nilCtor) = env.declarations["List.nil"],
            nilCtor.inductiveName == "List", nilCtor.levelParams.count == 1,
            nilCtor.numParams == 1, nilCtor.numFields == 0, nilCtor.ctorIndex == 0,
            case .constructor(let consCtor) = env.declarations["List.cons"],
            consCtor.inductiveName == "List", consCtor.levelParams.count == 1,
            consCtor.numParams == 1, consCtor.numFields == 2, consCtor.ctorIndex == 1
        else { return false }
        let uName = listInd.levelParams[0]
        // `List.{u} : Type u → Type u` (`Sort (succ (param u)) → Sort (succ (param u))`)
        guard case .forallE(_, let lDom, let lRet, _) = try env.expr(listInd.type),
            try isSortTypeParam(lDom, param: uName), try isSortTypeParam(lRet, param: uName)
        else { return false }
        // `List.nil.{u} : (α : Type u) → List.{u} α`
        let nilU = nilCtor.levelParams[0]
        guard case .forallE(_, let nDom, let nRet, _) = try env.expr(nilCtor.type),
            try isSortTypeParam(nDom, param: nilU),
            try isListApp(nRet, param: nilU, bvarIdx: 0)
        else { return false }
        // `List.cons.{u} : (α : Type u) → α → List.{u} α → List.{u} α`
        let consU = consCtor.levelParams[0]
        guard case .forallE(_, let cDom0, let cRest1, _) = try env.expr(consCtor.type),
            try isSortTypeParam(cDom0, param: consU),
            case .forallE(_, let cDom1, let cRest2, _) = try env.expr(cRest1),
            case .bvar(0) = try env.expr(cDom1),
            case .forallE(_, let cDom2, let cRet, _) = try env.expr(cRest2),
            try isListApp(cDom2, param: consU, bvarIdx: 1),
            try isListApp(cRet, param: consU, bvarIdx: 2)
        else { return false }
        return true
    }

    private func isSortTypeParam(_ exprID: Int, param: String) throws(LeanError) -> Bool {
        guard case .sort(let lvl) = try env.expr(exprID),
            case .succ(let inner) = try env.level(lvl),
            case .param(let p) = try env.level(inner)
        else { return false }
        return p == param
    }

    private func isListApp(_ exprID: Int, param: String, bvarIdx: Int) throws(LeanError) -> Bool {
        guard case .app(let fn, let arg) = try env.expr(exprID),
            case .bvar(let idx) = try env.expr(arg), idx == bvarIdx,
            case .const("List", let lvls) = try env.expr(fn), lvls.count == 1,
            case .param(let p) = try env.level(lvls[0])
        else { return false }
        return p == param
    }

    private func isCanonicalCharStructural() throws(LeanError) -> Bool {
        guard case .inductive(let charInd) = env.declarations["Char"],
            charInd.levelParams.isEmpty, charInd.numParams == 0, charInd.numIndices == 0,
            !charInd.constructors.isEmpty, try isSortType0(charInd.type),
            case .definition(_, let ofNatParams, let ofNatType, _) = env.declarations["Char.ofNat"],
            ofNatParams.isEmpty,
            case .forallE(_, let dom, let ret, _) = try env.expr(ofNatType),
            case .const("Nat", let dLvls) = try env.expr(dom), dLvls.isEmpty,
            case .const("Char", let rLvls) = try env.expr(ret), rLvls.isEmpty
        else { return false }
        return true
    }
}
