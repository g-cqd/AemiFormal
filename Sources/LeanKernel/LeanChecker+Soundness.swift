internal import FormalSupport

extension LeanChecker {
    /// Verifies that an axiom whose name is one of Lean's three standard axioms (`propext`,
    /// `Classical.choice`, `Quot.sound`) actually has the exact expected universe parameters and type (F14).
    mutating func validateStandardAxiom(name: String, levelParams: [String], type: Int) throws(LeanError) {
        switch name {
            case "propext":
                try validatePropextType(levelParams: levelParams, type: type)
            case "Classical.choice":
                try validateClassicalChoiceType(levelParams: levelParams, type: type)
            case "Quot.sound":
                try validateQuotSoundType(levelParams: levelParams, type: type)
            default:
                break
        }
    }

    /// Pins `propext : ∀ {a b : Prop}, (a ↔ b) → a = b` (0 level params).
    private mutating func validatePropextType(levelParams: [String], type: Int) throws(LeanError) {
        guard levelParams.isEmpty else {
            throw .typeMismatch(declaration: "propext", detail: "propext must have 0 universe parameters")
        }
        try validateCanonicalIff()
        try validateCanonicalEq()
        let prop = try env.internExpr(.sort(level: 0), budget: &budget)
        let u1 = try env.internLevel(.succ(0), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b1 = try env.internExpr(.bvar(1), budget: &budget)
        let b2 = try env.internExpr(.bvar(2), budget: &budget)
        let iffC = try env.internExpr(.const(name: "Iff", levels: []), budget: &budget)
        let iffAB = try env.internExpr(
            .app(fn: try env.internExpr(.app(fn: iffC, arg: b1), budget: &budget), arg: b0),
            budget: &budget
        )
        let eqC = try env.internExpr(.const(name: "Eq", levels: [u1]), budget: &budget)
        let eqProp = try env.internExpr(.app(fn: eqC, arg: prop), budget: &budget)
        let eqAB = try env.internExpr(
            .app(fn: try env.internExpr(.app(fn: eqProp, arg: b2), budget: &budget), arg: b1),
            budget: &budget
        )
        let inner = try env.internExpr(.forallE(name: "h", domain: iffAB, body: eqAB, info: .default), budget: &budget)
        let mid = try env.internExpr(.forallE(name: "b", domain: prop, body: inner, info: .implicit), budget: &budget)
        let expected = try env.internExpr(
            .forallE(name: "a", domain: prop, body: mid, info: .implicit),
            budget: &budget
        )
        guard try isDefEq(type, expected) else {
            throw .typeMismatch(declaration: "propext", detail: "forged propext axiom type")
        }
    }

    /// Pins `Classical.choice.{u} : {α : Sort u} → Nonempty α → α`.
    private mutating func validateClassicalChoiceType(levelParams: [String], type: Int) throws(LeanError) {
        guard levelParams.count == 1 else {
            throw .typeMismatch(declaration: "Classical.choice", detail: "invalid Classical.choice declaration")
        }
        try validateCanonicalNonempty()
        let u = try env.internLevel(.param(levelParams[0]), budget: &budget)
        let sortU = try env.internExpr(.sort(level: u), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b1 = try env.internExpr(.bvar(1), budget: &budget)
        let neC = try env.internExpr(.const(name: "Nonempty", levels: [u]), budget: &budget)
        let neA = try env.internExpr(.app(fn: neC, arg: b0), budget: &budget)
        let inner = try env.internExpr(.forallE(name: "h", domain: neA, body: b1, info: .default), budget: &budget)
        let expected = try env.internExpr(
            .forallE(name: "α", domain: sortU, body: inner, info: .implicit),
            budget: &budget
        )
        guard try isDefEq(type, expected) else {
            throw .typeMismatch(declaration: "Classical.choice", detail: "forged Classical.choice axiom type")
        }
    }

    /// Pins `Quot.sound.{u} : ∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b → Quot.mk r a = Quot.mk r b`.
    private mutating func validateQuotSoundType(levelParams: [String], type: Int) throws(LeanError) {
        guard levelParams.count == 1, env.declarations["Quot"] != nil, env.declarations["Quot.mk"] != nil else {
            throw .typeMismatch(declaration: "Quot.sound", detail: "Quot.sound requires Quot, Quot.mk, and Eq")
        }
        try validateCanonicalEq()
        let u = try env.internLevel(.param(levelParams[0]), budget: &budget)
        let sortU = try env.internExpr(.sort(level: u), budget: &budget)
        let prop = try env.internExpr(.sort(level: 0), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b1 = try env.internExpr(.bvar(1), budget: &budget)
        let b2 = try env.internExpr(.bvar(2), budget: &budget)
        let b3 = try env.internExpr(.bvar(3), budget: &budget)
        let b4 = try env.internExpr(.bvar(4), budget: &budget)
        let rTypeInner = try env.internExpr(
            .forallE(name: "_", domain: b1, body: prop, info: .default),
            budget: &budget
        )
        let rType = try env.internExpr(
            .forallE(name: "_", domain: b0, body: rTypeInner, info: .default),
            budget: &budget
        )
        // Under (α, r, a, b): α=b3, r=b2, a=b1, b=b0
        let rAB = try env.internExpr(
            .app(fn: try env.internExpr(.app(fn: b2, arg: b1), budget: &budget), arg: b0),
            budget: &budget
        )
        // Under (α, r, a, b, h): α=b4, r=b3, a=b2, b=b1, h=b0
        let quotC = try env.internExpr(.const(name: "Quot", levels: [u]), budget: &budget)
        let quotAR = try env.internExpr(
            .app(fn: try env.internExpr(.app(fn: quotC, arg: b4), budget: &budget), arg: b3),
            budget: &budget
        )
        let mkC = try env.internExpr(.const(name: "Quot.mk", levels: [u]), budget: &budget)
        let mkR = try env.internExpr(
            .app(fn: try env.internExpr(.app(fn: mkC, arg: b4), budget: &budget), arg: b3),
            budget: &budget
        )
        let mkA = try env.internExpr(.app(fn: mkR, arg: b2), budget: &budget)
        let mkB = try env.internExpr(.app(fn: mkR, arg: b1), budget: &budget)
        let eqC = try env.internExpr(.const(name: "Eq", levels: [u]), budget: &budget)
        let eqQuot = try env.internExpr(.app(fn: eqC, arg: quotAR), budget: &budget)
        let eqMk = try env.internExpr(
            .app(fn: try env.internExpr(.app(fn: eqQuot, arg: mkA), budget: &budget), arg: mkB),
            budget: &budget
        )
        let s4 = try env.internExpr(.forallE(name: "h", domain: rAB, body: eqMk, info: .default), budget: &budget)
        let s3 = try env.internExpr(.forallE(name: "b", domain: b2, body: s4, info: .implicit), budget: &budget)
        let s2 = try env.internExpr(.forallE(name: "a", domain: b1, body: s3, info: .implicit), budget: &budget)
        let s1 = try env.internExpr(.forallE(name: "r", domain: rType, body: s2, info: .implicit), budget: &budget)
        let expected = try env.internExpr(
            .forallE(name: "α", domain: sortU, body: s1, info: .implicit),
            budget: &budget
        )
        guard try isDefEq(type, expected) else {
            throw .typeMismatch(declaration: "Quot.sound", detail: "forged Quot.sound axiom type")
        }
    }
}
