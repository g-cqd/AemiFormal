internal import FormalSupport

extension LeanChecker {
    private struct PeanoContext {
        let zeroC: Int
        let succC: Int
        let fvarA: Int
        let fvarB: Int
        let succA: Int
        let succB: Int
    }

    /// Pre-verifies binary `Nat.*` declarations at admission time using **symbolic Peano-induction
    /// definitional equalities** over fresh free variables `a, b : Nat` (zero finite sampling —
    /// closes Report #17 `q5-Nat.add-correct-up-to-3-False` while recognizing both `Nat.rec` and
    /// Lean 4's `Nat.brecOn` definitions in `Init/Prelude.olean`).
    mutating func registerNatOpIfCanonical(_ name: String, decl: LeanDeclaration) throws(LeanError) {
        guard Self.isBinaryNatOp(name) else { return }
        guard try isCanonicalNatStructural() else {
            natOpAccelCache[name] = false
            return
        }
        switch decl {
            case .axiom(_, let params, _):
                natOpAccelCache[name] = params.isEmpty
            case .definition(_, let params, _, let val):
                guard params.isEmpty else {
                    natOpAccelCache[name] = false
                    return
                }
                natOpAccelCache[name] = false
                natOpAccelCache[name] = try matchesSymbolicPeanoEquations(name, value: val)
            default:
                natOpAccelCache[name] = false
        }
    }

    func canAccelerateNatOp(_ name: String) throws(LeanError) -> Bool {
        if let cached = natOpAccelCache[name] { return cached }
        guard case .axiom(_, let params, _) = env.declarations[name], params.isEmpty else { return false }
        return try isCanonicalNatStructural()
    }

    private mutating func matchesSymbolicPeanoEquations(_ name: String, value: Int) throws(LeanError) -> Bool {
        let natC = try env.internExpr(.const(name: "Nat", levels: []), budget: &budget)
        let zeroC = try env.internExpr(.const(name: "Nat.zero", levels: []), budget: &budget)
        let succC = try env.internExpr(.const(name: "Nat.succ", levels: []), budget: &budget)
        let fvarA = try env.freshFVar(name: "_nat_a", type: natC, budget: &budget)
        let fvarB = try env.freshFVar(name: "_nat_b", type: natC, budget: &budget)
        let ctx = PeanoContext(
            zeroC: zeroC,
            succC: succC,
            fvarA: fvarA,
            fvarB: fvarB,
            succA: try env.internExpr(.app(fn: succC, arg: fvarA), budget: &budget),
            succB: try env.internExpr(.app(fn: succC, arg: fvarB), budget: &budget)
        )
        switch name {
            case "Nat.add": return try matchesSymbolicNatAdd(value: value, ctx: ctx)
            case "Nat.mul": return try matchesSymbolicNatMul(value: value, ctx: ctx)
            case "Nat.sub": return try matchesSymbolicNatSub(value: value, ctx: ctx)
            case "Nat.ble": return try matchesSymbolicNatBoolCmp(value: value, ctx: ctx, zeroSuccIsTrue: true)
            case "Nat.beq": return try matchesSymbolicNatBoolCmp(value: value, ctx: ctx, zeroSuccIsTrue: false)
            default: return false
        }
    }

    private mutating func matchesSymbolicNatAdd(value: Int, ctx: PeanoContext) throws(LeanError) -> Bool {
        // Right-recursive Peano equations: `f a 0 ≡ a` and `f a (succ b) ≡ succ (f a b)`.
        let baseR = try applyArgs(value, args: [ctx.fvarA, ctx.zeroC])
        if try isDefEq(baseR, ctx.fvarA) {
            let lhs = try applyArgs(value, args: [ctx.fvarA, ctx.succB])
            let prev = try applyArgs(value, args: [ctx.fvarA, ctx.fvarB])
            let rhs = try env.internExpr(.app(fn: ctx.succC, arg: prev), budget: &budget)
            if try isDefEq(lhs, rhs) { return true }
        }
        // Left-recursive Peano equations: `f 0 b ≡ b` and `f (succ a) b ≡ succ (f a b)`.
        let baseL = try applyArgs(value, args: [ctx.zeroC, ctx.fvarB])
        if try isDefEq(baseL, ctx.fvarB) {
            let lhs = try applyArgs(value, args: [ctx.succA, ctx.fvarB])
            let prev = try applyArgs(value, args: [ctx.fvarA, ctx.fvarB])
            let rhs = try env.internExpr(.app(fn: ctx.succC, arg: prev), budget: &budget)
            if try isDefEq(lhs, rhs) { return true }
        }
        return false
    }

    private mutating func matchesSymbolicNatMul(value: Int, ctx: PeanoContext) throws(LeanError) -> Bool {
        guard natOpAccelCache["Nat.add"] == true else { return false }
        let addC = try env.internExpr(.const(name: "Nat.add", levels: []), budget: &budget)
        // Right-recursive: `f a 0 ≡ 0` and `f a (succ b) ≡ Nat.add (f a b) a` (or `Nat.add a (f a b)`).
        if try isDefEq(try applyArgs(value, args: [ctx.fvarA, ctx.zeroC]), ctx.zeroC) {
            let lhs = try applyArgs(value, args: [ctx.fvarA, ctx.succB])
            let prev = try applyArgs(value, args: [ctx.fvarA, ctx.fvarB])
            if try isDefEq(lhs, try applyArgs(addC, args: [prev, ctx.fvarA])) { return true }
            if try isDefEq(lhs, try applyArgs(addC, args: [ctx.fvarA, prev])) { return true }
        }
        // Left-recursive: `f 0 b ≡ 0` and `f (succ a) b ≡ Nat.add (f a b) b` (or `Nat.add b (f a b)`).
        if try isDefEq(try applyArgs(value, args: [ctx.zeroC, ctx.fvarB]), ctx.zeroC) {
            let lhs = try applyArgs(value, args: [ctx.succA, ctx.fvarB])
            let prev = try applyArgs(value, args: [ctx.fvarA, ctx.fvarB])
            if try isDefEq(lhs, try applyArgs(addC, args: [prev, ctx.fvarB])) { return true }
            if try isDefEq(lhs, try applyArgs(addC, args: [ctx.fvarB, prev])) { return true }
        }
        return false
    }

    private mutating func matchesSymbolicNatSub(value: Int, ctx: PeanoContext) throws(LeanError) -> Bool {
        guard case .definition(_, let pParams, _, let predVal) = env.declarations["Nat.pred"],
            pParams.isEmpty
        else { return false }
        let pred0 = try env.internExpr(.app(fn: predVal, arg: ctx.zeroC), budget: &budget)
        let predS = try env.internExpr(.app(fn: predVal, arg: ctx.succB), budget: &budget)
        guard try isDefEq(pred0, ctx.zeroC), try isDefEq(predS, ctx.fvarB) else { return false }
        let baseR = try applyArgs(value, args: [ctx.fvarA, ctx.zeroC])
        guard try isDefEq(baseR, ctx.fvarA) else { return false }
        let predC = try env.internExpr(.const(name: "Nat.pred", levels: []), budget: &budget)
        let lhs = try applyArgs(value, args: [ctx.fvarA, ctx.succB])
        let prev = try applyArgs(value, args: [ctx.fvarA, ctx.fvarB])
        let rhs = try env.internExpr(.app(fn: predC, arg: prev), budget: &budget)
        return try isDefEq(lhs, rhs)
    }

    private mutating func matchesSymbolicNatBoolCmp(
        value: Int,
        ctx: PeanoContext,
        zeroSuccIsTrue: Bool
    ) throws(LeanError) -> Bool {
        guard try isCanonicalBoolStructural() else { return false }
        let trueC = try env.internExpr(.const(name: "Bool.true", levels: []), budget: &budget)
        let falseC = try env.internExpr(.const(name: "Bool.false", levels: []), budget: &budget)
        let zeroSuccTarget = zeroSuccIsTrue ? trueC : falseC
        let c00 = try applyArgs(value, args: [ctx.zeroC, ctx.zeroC])
        let c0s = try applyArgs(value, args: [ctx.zeroC, ctx.succB])
        let cs0 = try applyArgs(value, args: [ctx.succA, ctx.zeroC])
        guard try isDefEq(c00, trueC), try isDefEq(c0s, zeroSuccTarget), try isDefEq(cs0, falseC) else {
            return false
        }
        let lhs = try applyArgs(value, args: [ctx.succA, ctx.succB])
        let rhs = try applyArgs(value, args: [ctx.fvarA, ctx.fvarB])
        return try isDefEq(lhs, rhs)
    }
}
