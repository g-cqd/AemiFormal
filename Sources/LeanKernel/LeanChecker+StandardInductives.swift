internal import FormalSupport

extension LeanChecker {
    /// Pins the canonical inductive definition of `Eq.{u} : {α : Sort u} → α → α → Prop`
    /// with sole constructor `Eq.refl.{u} : ∀ {α : Sort u} (a : α), Eq.{u} α a a` (RT-LK3).
    mutating func validateCanonicalEq() throws(LeanError) {
        guard case .inductive(let eqInd) = env.declarations["Eq"],
            eqInd.levelParams.count == 1, eqInd.numParams == 2, eqInd.numIndices == 1,
            eqInd.constructors == ["Eq.refl"],
            case .constructor(let reflCtor) = env.declarations["Eq.refl"],
            reflCtor.inductiveName == "Eq", reflCtor.levelParams.count == 1,
            reflCtor.numParams == 2, reflCtor.numFields == 0
        else {
            throw .typeMismatch(declaration: "Eq", detail: "forged or non-canonical Eq inductive declaration")
        }
        let u = try env.internLevel(.param(eqInd.levelParams[0]), budget: &budget)
        let sortU = try env.internExpr(.sort(level: u), budget: &budget)
        let prop = try env.internExpr(.sort(level: 0), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b1 = try env.internExpr(.bvar(1), budget: &budget)
        let s2 = try env.internExpr(.forallE(name: "b", domain: b1, body: prop, info: .default), budget: &budget)
        let s1 = try env.internExpr(.forallE(name: "a", domain: b0, body: s2, info: .default), budget: &budget)
        let expectedIndType = try env.internExpr(
            .forallE(name: "α", domain: sortU, body: s1, info: .implicit),
            budget: &budget
        )
        guard try isDefEq(eqInd.type, expectedIndType) else {
            throw .typeMismatch(declaration: "Eq", detail: "forged Eq inductive type")
        }

        let uR = try env.internLevel(.param(reflCtor.levelParams[0]), budget: &budget)
        let sortUR = try env.internExpr(.sort(level: uR), budget: &budget)
        let eqC = try env.internExpr(.const(name: "Eq", levels: [uR]), budget: &budget)
        let eqAA = try env.internExpr(
            .app(
                fn: try env.internExpr(
                    .app(fn: try env.internExpr(.app(fn: eqC, arg: b1), budget: &budget), arg: b0),
                    budget: &budget
                ),
                arg: b0
            ),
            budget: &budget
        )
        let reflInner = try env.internExpr(.forallE(name: "a", domain: b0, body: eqAA, info: .default), budget: &budget)
        let expectedReflType = try env.internExpr(
            .forallE(name: "α", domain: sortUR, body: reflInner, info: .implicit),
            budget: &budget
        )
        guard try isDefEq(reflCtor.type, expectedReflType) else {
            throw .typeMismatch(declaration: "Eq.refl", detail: "forged Eq.refl constructor type")
        }
    }

    /// Pins the canonical inductive definition of `Iff : Prop → Prop → Prop`
    /// with sole constructor `Iff.intro : ∀ {a b : Prop}, (a → b) → (b → a) → Iff a b` (RT-LK3).
    mutating func validateCanonicalIff() throws(LeanError) {
        guard case .inductive(let iffInd) = env.declarations["Iff"],
            iffInd.levelParams.isEmpty, iffInd.numParams == 2, iffInd.numIndices == 0,
            iffInd.constructors == ["Iff.intro"],
            case .constructor(let introCtor) = env.declarations["Iff.intro"],
            introCtor.inductiveName == "Iff", introCtor.levelParams.isEmpty,
            introCtor.numParams == 2, introCtor.numFields == 2
        else {
            throw .typeMismatch(declaration: "Iff", detail: "forged or non-canonical Iff inductive declaration")
        }
        let prop = try env.internExpr(.sort(level: 0), budget: &budget)
        let s1 = try env.internExpr(.forallE(name: "b", domain: prop, body: prop, info: .default), budget: &budget)
        let expectedIndType = try env.internExpr(
            .forallE(name: "a", domain: prop, body: s1, info: .default),
            budget: &budget
        )
        guard try isDefEq(iffInd.type, expectedIndType) else {
            throw .typeMismatch(declaration: "Iff", detail: "forged Iff inductive type")
        }

        let b1 = try env.internExpr(.bvar(1), budget: &budget)
        let b2 = try env.internExpr(.bvar(2), budget: &budget)
        let b3 = try env.internExpr(.bvar(3), budget: &budget)
        // under (a, b): a=b1, b=b0 -> (a -> b) has domain b1, body b1 (shifted +1)
        let aToB = try env.internExpr(.forallE(name: "_", domain: b1, body: b1, info: .default), budget: &budget)
        // under (a, b, mp): a=b2, b=b1 -> (b -> a) has domain b1, body b3 (shifted +1)
        let bToA = try env.internExpr(.forallE(name: "_", domain: b1, body: b3, info: .default), budget: &budget)
        // under (a, b, mp, mpr): a=b3, b=b2
        let iffC = try env.internExpr(.const(name: "Iff", levels: []), budget: &budget)
        let iffAB = try env.internExpr(
            .app(fn: try env.internExpr(.app(fn: iffC, arg: b3), budget: &budget), arg: b2),
            budget: &budget
        )
        let c3 = try env.internExpr(.forallE(name: "mpr", domain: bToA, body: iffAB, info: .default), budget: &budget)
        let c2 = try env.internExpr(.forallE(name: "mp", domain: aToB, body: c3, info: .default), budget: &budget)
        let c1 = try env.internExpr(.forallE(name: "b", domain: prop, body: c2, info: .implicit), budget: &budget)
        let expectedIntroType = try env.internExpr(
            .forallE(name: "a", domain: prop, body: c1, info: .implicit),
            budget: &budget
        )
        guard try isDefEq(introCtor.type, expectedIntroType) else {
            throw .typeMismatch(declaration: "Iff.intro", detail: "forged Iff.intro constructor type")
        }
    }

    /// Pins the canonical inductive definition of `Nonempty.{u} : Sort u → Prop`
    /// with sole constructor `Nonempty.intro.{u} : ∀ {α : Sort u}, α → Nonempty.{u} α` (RT-LK3).
    mutating func validateCanonicalNonempty() throws(LeanError) {
        guard case .inductive(let neInd) = env.declarations["Nonempty"],
            neInd.levelParams.count == 1, neInd.numParams == 1, neInd.numIndices == 0,
            neInd.constructors == ["Nonempty.intro"],
            case .constructor(let introCtor) = env.declarations["Nonempty.intro"],
            introCtor.inductiveName == "Nonempty", introCtor.levelParams.count == 1,
            introCtor.numParams == 1, introCtor.numFields == 1
        else {
            throw .typeMismatch(
                declaration: "Nonempty",
                detail: "forged or non-canonical Nonempty inductive declaration"
            )
        }
        let u = try env.internLevel(.param(neInd.levelParams[0]), budget: &budget)
        let sortU = try env.internExpr(.sort(level: u), budget: &budget)
        let prop = try env.internExpr(.sort(level: 0), budget: &budget)
        let expectedIndType = try env.internExpr(
            .forallE(name: "α", domain: sortU, body: prop, info: .default),
            budget: &budget
        )
        guard try isDefEq(neInd.type, expectedIndType) else {
            throw .typeMismatch(declaration: "Nonempty", detail: "forged Nonempty inductive type")
        }

        let uI = try env.internLevel(.param(introCtor.levelParams[0]), budget: &budget)
        let sortUI = try env.internExpr(.sort(level: uI), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b1 = try env.internExpr(.bvar(1), budget: &budget)
        let neC = try env.internExpr(.const(name: "Nonempty", levels: [uI]), budget: &budget)
        let neA = try env.internExpr(.app(fn: neC, arg: b1), budget: &budget)
        let introInner = try env.internExpr(
            .forallE(name: "val", domain: b0, body: neA, info: .default),
            budget: &budget
        )
        let expectedIntroType = try env.internExpr(
            .forallE(name: "α", domain: sortUI, body: introInner, info: .implicit),
            budget: &budget
        )
        guard try isDefEq(introCtor.type, expectedIntroType) else {
            throw .typeMismatch(declaration: "Nonempty.intro", detail: "forged Nonempty.intro constructor type")
        }
    }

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
        else {
            return false
        }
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

    /// Structural check (zero `whnf`/`isDefEq` recursion!) that `String` is a legitimate `Type 0` inductive
    /// with 1 constructor before typing `.litStr` (Report #12 `n4`).
    mutating func validateCanonicalString() throws(LeanError) {
        if stringCanonicalValidated { return }
        guard case .inductive(let strInd) = env.declarations["String"],
            strInd.levelParams.isEmpty, strInd.numParams == 0, strInd.numIndices == 0,
            strInd.constructors.count == 1,
            case .sort(let indLvl) = try env.expr(strInd.type),
            case .succ(let innerLvl) = try env.level(indLvl),
            case .zero = try env.level(innerLvl)
        else {
            throw .typeMismatch(declaration: "String", detail: "forged or non-canonical String inductive declaration")
        }
        stringCanonicalValidated = true
    }

    /// Returns `true` iff `name` may soundly be accelerated by `evalBinaryNatOp` without disagreeing
    /// with its environment declaration (Report #12 `n3-forged-Nat.add-accel-vs-delta`).
    mutating func canAccelerateNatOp(_ name: String) throws(LeanError) -> Bool {
        // Report #12 (`n3-forged-Nat.add-accel-vs-delta`): only accelerate binary `Nat.*` when
        // `Nat` is canonical AND the declaration is either an opaque kernel `.axiom` OR a legitimate
        // recursive `Nat.rec`-based definition (never a forged constant-zero body like `fun _ _ => 0`!).
        guard try isCanonicalNatStructural() else { return false }
        switch env.declarations[name] {
            case .axiom(_, let params, _):
                return params.isEmpty
            case .definition(_, let params, _, let val):
                guard params.isEmpty else { return false }
                let allowedRefs: Set<String> = [
                    "Nat.rec", "Nat.casesOn", "Nat.brecOn",
                    "Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.ble", "Nat.beq"
                ]
                return try exprContainsAnyConstant(val, in: allowedRefs)
            default:
                return false
        }
    }

    private mutating func exprContainsAnyConstant(_ root: Int, in targets: Set<String>) throws(LeanError) -> Bool {
        var stack = [root]
        var visited: Set<Int> = []
        while let id = stack.popLast() {
            if !visited.insert(id).inserted { continue }
            do { try budget.consumeSteps(operation: "LeanChecker.exprContainsConstant") } catch { throw .limit(error) }
            switch try env.expr(id) {
                case .const(let n, _):
                    if targets.contains(n) { return true }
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
                case .proj(_, _, let s):
                    stack.append(s)
                case .bvar, .fvar, .sort, .litNat, .litStr:
                    break
            }
        }
        return false
    }
}
