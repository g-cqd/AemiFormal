internal import FormalSupport

extension LeanChecker {
    /// Validates a `.quotient` declaration: name must be one of Lean 4's exact four quotient
    /// primitives (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) and its universe parameters & type
    /// must be definitionally equal to the canonical Lean 4 kernel type (F14).
    mutating func validateQuotient(name: String, levelParams: [String], type: Int) throws(LeanError) {
        switch name {
            case "Quot":
                try validateQuotType(levelParams: levelParams, type: type)
            case "Quot.mk":
                try validateQuotMkType(levelParams: levelParams, type: type)
            case "Quot.lift":
                try validateQuotLiftType(levelParams: levelParams, type: type)
            case "Quot.ind":
                try validateQuotIndType(levelParams: levelParams, type: type)
            default:
                throw .typeMismatch(
                    declaration: name,
                    detail:
                        "unsupported quotient declaration `\(name)` (only Quot, Quot.mk, Quot.lift, Quot.ind allowed)"
                )
        }
    }

    /// `Quot.{u} : {α : Sort u} → (α → α → Prop) → Sort u`
    private mutating func validateQuotType(levelParams: [String], type: Int) throws(LeanError) {
        guard levelParams.count == 1 else {
            throw .typeMismatch(declaration: "Quot", detail: "Quot must have 1 universe parameter")
        }
        let u = try env.internLevel(.param(levelParams[0]), budget: &budget)
        let sortU = try env.internExpr(.sort(level: u), budget: &budget)
        let prop = try env.internExpr(.sort(level: 0), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b1 = try env.internExpr(.bvar(1), budget: &budget)
        let rInner = try env.internExpr(.forallE(name: "_", domain: b1, body: prop, info: .default), budget: &budget)
        let rType = try env.internExpr(.forallE(name: "_", domain: b0, body: rInner, info: .default), budget: &budget)
        let step1 = try env.internExpr(.forallE(name: "r", domain: rType, body: sortU, info: .default), budget: &budget)
        let expected = try env.internExpr(
            .forallE(name: "α", domain: sortU, body: step1, info: .implicit),
            budget: &budget
        )
        guard try isDefEq(type, expected) else {
            throw .typeMismatch(declaration: "Quot", detail: "forged Quot primitive type")
        }
    }

    /// `Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → α → Quot r`
    private mutating func validateQuotMkType(levelParams: [String], type: Int) throws(LeanError) {
        guard levelParams.count == 1, env.declarations["Quot"] != nil else {
            throw .typeMismatch(declaration: "Quot.mk", detail: "invalid Quot.mk declaration")
        }
        let u = try env.internLevel(.param(levelParams[0]), budget: &budget)
        let sortU = try env.internExpr(.sort(level: u), budget: &budget)
        let prop = try env.internExpr(.sort(level: 0), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b1 = try env.internExpr(.bvar(1), budget: &budget)
        let b2 = try env.internExpr(.bvar(2), budget: &budget)
        let rInner = try env.internExpr(.forallE(name: "_", domain: b1, body: prop, info: .default), budget: &budget)
        let rType = try env.internExpr(.forallE(name: "_", domain: b0, body: rInner, info: .default), budget: &budget)
        let quotC = try env.internExpr(.const(name: "Quot", levels: [u]), budget: &budget)
        let ret = try env.internExpr(
            .app(fn: try env.internExpr(.app(fn: quotC, arg: b2), budget: &budget), arg: b1),
            budget: &budget
        )
        let s2 = try env.internExpr(.forallE(name: "a", domain: b1, body: ret, info: .default), budget: &budget)
        let s1 = try env.internExpr(.forallE(name: "r", domain: rType, body: s2, info: .default), budget: &budget)
        let expected = try env.internExpr(
            .forallE(name: "α", domain: sortU, body: s1, info: .implicit),
            budget: &budget
        )
        guard try isDefEq(type, expected) else {
            throw .typeMismatch(declaration: "Quot.mk", detail: "forged Quot.mk primitive type")
        }
    }

    /// `Quot.lift.{u, v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) → (∀ a b, r a b → f a = f b) → Quot r → β`
    private mutating func validateQuotLiftType(levelParams: [String], type: Int) throws(LeanError) {
        guard levelParams.count == 2, env.declarations["Quot"] != nil else {
            throw .typeMismatch(declaration: "Quot.lift", detail: "invalid Quot.lift declaration")
        }
        try validateCanonicalEq()
        let u = try env.internLevel(.param(levelParams[0]), budget: &budget)
        let v = try env.internLevel(.param(levelParams[1]), budget: &budget)
        let sortU = try env.internExpr(.sort(level: u), budget: &budget)
        let sortV = try env.internExpr(.sort(level: v), budget: &budget)
        let prop = try env.internExpr(.sort(level: 0), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b1 = try env.internExpr(.bvar(1), budget: &budget)
        let b2 = try env.internExpr(.bvar(2), budget: &budget)
        let b3 = try env.internExpr(.bvar(3), budget: &budget)
        let b4 = try env.internExpr(.bvar(4), budget: &budget)
        let rInner = try env.internExpr(.forallE(name: "_", domain: b1, body: prop, info: .default), budget: &budget)
        let rType = try env.internExpr(.forallE(name: "_", domain: b0, body: rInner, info: .default), budget: &budget)
        // under (α, r, β): α = b2, r = b1, β = b0
        let fType = try env.internExpr(.forallE(name: "_", domain: b2, body: b1, info: .default), budget: &budget)
        // under (α, r, β, f, a, b): α = b5, r = b4, β = b3, f = b2, a = b1, b = b0
        let rAB = try env.internExpr(
            .app(fn: try env.internExpr(.app(fn: b4, arg: b1), budget: &budget), arg: b0),
            budget: &budget
        )
        // under (α, r, β, f, a, b, h): β = b4, f = b3, a = b2, b = b1
        let eqC = try env.internExpr(.const(name: "Eq", levels: [v]), budget: &budget)
        let fA = try env.internExpr(.app(fn: b3, arg: b2), budget: &budget)
        let fB = try env.internExpr(.app(fn: b3, arg: b1), budget: &budget)
        let eqFAFB = try env.internExpr(
            .app(
                fn: try env.internExpr(
                    .app(fn: try env.internExpr(.app(fn: eqC, arg: b4), budget: &budget), arg: fA),
                    budget: &budget
                ),
                arg: fB
            ),
            budget: &budget
        )
        let hBody = try env.internExpr(.forallE(name: "_", domain: rAB, body: eqFAFB, info: .default), budget: &budget)
        // under (α, r, β, f, a): α = b4
        let hB = try env.internExpr(.forallE(name: "b", domain: b4, body: hBody, info: .default), budget: &budget)
        // under (α, r, β, f): α = b3
        let hType = try env.internExpr(.forallE(name: "a", domain: b3, body: hB, info: .default), budget: &budget)
        // under (α, r, β, f, h): α = b4, r = b3, β = b2
        let quotC = try env.internExpr(.const(name: "Quot", levels: [u]), budget: &budget)
        let quotAR = try env.internExpr(
            .app(fn: try env.internExpr(.app(fn: quotC, arg: b4), budget: &budget), arg: b3),
            budget: &budget
        )
        // under (α, r, β, f, h, q): β = b3
        let s5 = try env.internExpr(.forallE(name: "q", domain: quotAR, body: b3, info: .default), budget: &budget)
        let s4 = try env.internExpr(.forallE(name: "h", domain: hType, body: s5, info: .default), budget: &budget)
        let s3 = try env.internExpr(.forallE(name: "f", domain: fType, body: s4, info: .default), budget: &budget)
        let s2 = try env.internExpr(.forallE(name: "β", domain: sortV, body: s3, info: .implicit), budget: &budget)
        let s1 = try env.internExpr(.forallE(name: "r", domain: rType, body: s2, info: .implicit), budget: &budget)
        let expected = try env.internExpr(
            .forallE(name: "α", domain: sortU, body: s1, info: .implicit),
            budget: &budget
        )
        guard try isDefEq(type, expected) else {
            throw .typeMismatch(declaration: "Quot.lift", detail: "forged Quot.lift primitive type")
        }
    }

    /// `Quot.ind.{u} : ∀ {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop}, (∀ a, β (Quot.mk r a)) → ∀ q, β q`
    private mutating func validateQuotIndType(levelParams: [String], type: Int) throws(LeanError) {
        guard levelParams.count == 1, env.declarations["Quot"] != nil, env.declarations["Quot.mk"] != nil else {
            throw .typeMismatch(declaration: "Quot.ind", detail: "invalid Quot.ind declaration")
        }
        let u = try env.internLevel(.param(levelParams[0]), budget: &budget)
        let sortU = try env.internExpr(.sort(level: u), budget: &budget)
        let prop = try env.internExpr(.sort(level: 0), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b1 = try env.internExpr(.bvar(1), budget: &budget)
        let b2 = try env.internExpr(.bvar(2), budget: &budget)
        let b3 = try env.internExpr(.bvar(3), budget: &budget)
        let rInner = try env.internExpr(.forallE(name: "_", domain: b1, body: prop, info: .default), budget: &budget)
        let rType = try env.internExpr(.forallE(name: "_", domain: b0, body: rInner, info: .default), budget: &budget)
        let quotC = try env.internExpr(.const(name: "Quot", levels: [u]), budget: &budget)
        let quotAR = try env.internExpr(
            .app(fn: try env.internExpr(.app(fn: quotC, arg: b1), budget: &budget), arg: b0),
            budget: &budget
        )
        let betaType = try env.internExpr(
            .forallE(name: "_", domain: quotAR, body: prop, info: .default),
            budget: &budget
        )
        // under (α, r, β, a): α = b3, r = b2, β = b1, a = b0
        let mkC = try env.internExpr(.const(name: "Quot.mk", levels: [u]), budget: &budget)
        let mkA = try env.internExpr(
            .app(
                fn: try env.internExpr(
                    .app(fn: try env.internExpr(.app(fn: mkC, arg: b3), budget: &budget), arg: b2),
                    budget: &budget
                ),
                arg: b0
            ),
            budget: &budget
        )
        let betaMkA = try env.internExpr(.app(fn: b1, arg: mkA), budget: &budget)
        let hType = try env.internExpr(.forallE(name: "a", domain: b2, body: betaMkA, info: .default), budget: &budget)
        // under (α, r, β, h): α = b3, r = b2, β = b1
        let quotAR2 = try env.internExpr(
            .app(fn: try env.internExpr(.app(fn: quotC, arg: b3), budget: &budget), arg: b2),
            budget: &budget
        )
        let betaQ = try env.internExpr(.app(fn: b2, arg: b0), budget: &budget)
        let s4 = try env.internExpr(.forallE(name: "q", domain: quotAR2, body: betaQ, info: .default), budget: &budget)
        let s3 = try env.internExpr(.forallE(name: "h", domain: hType, body: s4, info: .default), budget: &budget)
        let s2 = try env.internExpr(.forallE(name: "β", domain: betaType, body: s3, info: .implicit), budget: &budget)
        let s1 = try env.internExpr(.forallE(name: "r", domain: rType, body: s2, info: .implicit), budget: &budget)
        let expected = try env.internExpr(
            .forallE(name: "α", domain: sortU, body: s1, info: .implicit),
            budget: &budget
        )
        guard try isDefEq(type, expected) else {
            throw .typeMismatch(declaration: "Quot.ind", detail: "forged Quot.ind primitive type")
        }
    }
}
