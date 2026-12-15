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
        guard case .sort(let indLvl) = try env.expr(boolInd.type),
            case .succ(let innerLvl) = try env.level(indLvl),
            case .zero = try env.level(innerLvl)
        else { return false }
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

    /// Structural check (zero `whnf`/`inferType` recursion!) that `String` is a legitimate `Type 0`
    /// inductive whose constructor fields are ALL structurally inhabited `Type`s (`n4`, `q3`, `q4`).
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
            guard try isStructurallyInhabitedType(dom) else {
                throw .typeMismatch(
                    declaration: "String",
                    detail:
                        "String constructor `\(ctorName)` field is not a structurally inhabited Type (forged String)"
                )
            }
            cur = body
        }
        stringCanonicalValidated = true
    }

    /// Strictly iterative least-fixed-point inhabitance check over `Type`-level inductives (`q3`, `q4`).
    private func isStructurallyInhabitedType(_ rootExprID: Int) throws(LeanError) -> Bool {
        guard let rootHead = try typeLevelInductiveHead(of: rootExprID) else { return false }
        let reachable = try collectReachableTypeInductives(from: rootHead)
        var inhabited: Set<String> = []
        for _ in 0 ..< reachable.count {
            var changed = false
            for indName in reachable where !inhabited.contains(indName) {
                if try hasInhabitedConstructor(indName, inhabited: inhabited) {
                    inhabited.insert(indName)
                    changed = true
                }
            }
            if !changed || inhabited.contains(rootHead) { break }
        }
        return inhabited.contains(rootHead)
    }

    private func collectReachableTypeInductives(from rootHead: String) throws(LeanError) -> [String] {
        var reachable: [String] = [rootHead]
        var seen: Set<String> = [rootHead]
        var cursor = 0
        while cursor < reachable.count && reachable.count < 64 {
            let indName = reachable[cursor]
            cursor += 1
            guard case .inductive(let indInfo) = env.declarations[indName] else { continue }
            for ctorName in indInfo.constructors {
                guard case .constructor(let ctorInfo) = env.declarations[ctorName] else { continue }
                for fieldDom in try constructorFieldDomains(ctorInfo) {
                    if let dep = try typeLevelInductiveHead(of: fieldDom), seen.insert(dep).inserted {
                        reachable.append(dep)
                    }
                }
            }
        }
        return reachable
    }

    private func hasInhabitedConstructor(_ indName: String, inhabited: Set<String>) throws(LeanError) -> Bool {
        guard case .inductive(let indInfo) = env.declarations[indName] else { return false }
        for ctorName in indInfo.constructors {
            guard case .constructor(let ctorInfo) = env.declarations[ctorName] else { continue }
            let fieldDoms = try constructorFieldDomains(ctorInfo)
            guard fieldDoms.count == ctorInfo.numFields else { continue }
            var allOK = true
            for dom in fieldDoms {
                guard let dep = try typeLevelInductiveHead(of: dom), inhabited.contains(dep) else {
                    allOK = false
                    break
                }
            }
            if allOK { return true }
        }
        return false
    }

    private func typeLevelInductiveHead(of exprID: Int) throws(LeanError) -> String? {
        var cur = exprID
        var steps = 0
        while case .app(let fn, _) = try env.expr(cur), steps < 32 {
            cur = fn
            steps += 1
        }
        guard case .const(let headName, _) = try env.expr(cur),
            case .inductive(let headInd) = env.declarations[headName],
            !headInd.constructors.isEmpty
        else { return nil }
        var tCur = headInd.type
        var tSteps = 0
        while case .forallE(_, _, let body, _) = try env.expr(tCur), tSteps < 32 {
            tCur = body
            tSteps += 1
        }
        guard case .sort(let lvl) = try env.expr(tCur), case .succ = try env.level(lvl) else { return nil }
        return headName
    }

    private func constructorFieldDomains(_ ctorInfo: LeanDeclaration.ConstructorInfo) throws(LeanError) -> [Int] {
        var cCur = ctorInfo.type
        for _ in 0 ..< ctorInfo.numParams {
            guard case .forallE(_, _, let body, _) = try env.expr(cCur) else { return [] }
            cCur = body
        }
        var doms: [Int] = []
        doms.reserveCapacity(ctorInfo.numFields)
        for _ in 0 ..< ctorInfo.numFields {
            guard case .forallE(_, let dom, let body, _) = try env.expr(cCur) else { return [] }
            doms.append(dom)
            cCur = body
        }
        return doms
    }
}
