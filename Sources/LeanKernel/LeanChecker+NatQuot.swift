internal import FormalSupport

extension LeanChecker {
    /// Kernel `Nat` binary/unary reductions (Lean 4 `reduce_nat` extension): reduces in `O(1)` when
    /// arguments evaluate to `.litNat`, falling back to normal unfolding for symbolic `Nat` terms.
    mutating func reduceNatPrimitive(name: String, reversedArgs: [Int]) throws(LeanError) -> (expr: Int, consumed: Int)?
    {
        if name == "Nat.succ", let raw = reversedArgs.last {
            let arg = try whnf(raw)
            if let n = try asNatLiteral(arg) {
                return (try env.internExpr(.litNat(n.succ()), budget: &budget), 1)
            }
            return nil
        }
        guard reversedArgs.count >= 2 else { return nil }
        let isBinaryNat =
            name == "Nat.add" || name == "Nat.sub" || name == "Nat.mul" || name == "Nat.div" || name == "Nat.mod"
            || name == "Nat.beq" || name == "Nat.ble"
        guard isBinaryNat else { return nil }

        let lhsArg = try whnf(reversedArgs[reversedArgs.count - 1])
        let rhsArg = try whnf(reversedArgs[reversedArgs.count - 2])
        guard let a = try asNatLiteral(lhsArg), let b = try asNatLiteral(rhsArg) else { return nil }

        switch name {
            case "Nat.add":
                return (try env.internExpr(.litNat(a.add(b)), budget: &budget), 2)
            case "Nat.sub":
                return (try env.internExpr(.litNat(a.sub(b)), budget: &budget), 2)
            case "Nat.mul":
                return (try env.internExpr(.litNat(a.mul(b)), budget: &budget), 2)
            case "Nat.div":
                return (try env.internExpr(.litNat(a.divMod(b).quotient), budget: &budget), 2)
            case "Nat.mod":
                return (try env.internExpr(.litNat(a.divMod(b).remainder), budget: &budget), 2)
            case "Nat.beq":
                return (try boolConst(a == b), 2)
            case "Nat.ble":
                return (try boolConst(a <= b), 2)
            default:
                return nil
        }
    }

    /// Converts `.litNat(n)` or `Nat.zero` into a `BigNat` when syntactically a literal numeral.
    func asNatLiteral(_ exprID: Int) throws(LeanError) -> BigNat? {
        switch try env.expr(exprID) {
            case .litNat(let n): return n
            case .const(let name, let lvls) where name == "Nat.zero" && lvls.isEmpty: return .zero
            default: return nil
        }
    }

    /// Expands a `BigNat` literal one step into constructor form (`Nat.zero` or `Nat.succ (.litNat (n-1))`).
    mutating func natLitToCtor(_ value: BigNat) throws(LeanError) -> Int {
        if value.isZero {
            return try env.internExpr(.const(name: "Nat.zero", levels: []), budget: &budget)
        }
        let succConst = try env.internExpr(.const(name: "Nat.succ", levels: []), budget: &budget)
        let predLit = try env.internExpr(.litNat(value.pred()), budget: &budget)
        return try env.internExpr(.app(fn: succConst, arg: predLit), budget: &budget)
    }

    /// Quotient reduction rule: `Quot.lift α r β f h (Quot.mk α r a)` reduces to `f a`.
    mutating func reduceQuotLift(forwardArgs: [Int], reducedMajor: Int) throws(LeanError) -> Int? {
        guard forwardArgs.count >= 6 else { return nil }
        let (mkHead, mkArgs) = try collectAppSpine(reducedMajor)
        guard case .const(let mkName, _) = try env.expr(mkHead), mkName == "Quot.mk", mkArgs.count == 3 else {
            return nil
        }
        return try env.internExpr(.app(fn: forwardArgs[3], arg: mkArgs[2]), budget: &budget)
    }

    /// K-recursor reduction (`k: true`, e.g. `Eq.rec`): reduces even on abstract proofs when the
    /// major premise's inferred type equates the constructor's indices (`a ≡ b`).
    mutating func applyKRule(
        _ rec: LeanDeclaration.RecursorInfo,
        levels: [Int],
        forwardArgs: [Int],
        majorExpr: Int
    ) throws(LeanError) -> Int? {
        guard rec.isK, rec.rules.count == 1, let ruleRHS = rec.rules.values.first else { return nil }
        guard case .inductive(let indInfo) = env.declarations[rec.inductiveName],
            indInfo.constructors.count == 1,
            let ctorName = indInfo.constructors.first,
            case .constructor(let ctorInfo) = env.declarations[ctorName],
            ctorInfo.numFields == 0
        else { return nil }

        let majorType = try whnf(try inferType(majorExpr))
        let (typeHead, typeArgs) = try collectAppSpine(majorType)
        guard case .const(let headName, let indLevels) = try env.expr(typeHead), headName == rec.inductiveName else {
            return nil
        }
        // Build the constructor applied to the inductive's parameters and verify its type matches `majorType`.
        var ctorApp = try env.internExpr(.const(name: ctorName, levels: indLevels), budget: &budget)
        for paramArg in typeArgs.prefix(rec.numParams) {
            ctorApp = try env.internExpr(.app(fn: ctorApp, arg: paramArg), budget: &budget)
        }
        let ctorType = try inferType(ctorApp)
        guard try isDefEq(ctorType, majorType) else { return nil }

        var result = try instantiateDecl(ruleRHS, params: rec.levelParams, levels: levels)
        let prefixCount = rec.numParams + rec.numMotives + rec.numMinors
        for arg in forwardArgs[0 ..< prefixCount] {
            result = try env.internExpr(.app(fn: result, arg: arg), budget: &budget)
        }
        return result
    }

    private mutating func boolConst(_ value: Bool) throws(LeanError) -> Int {
        let name = value ? "Bool.true" : "Bool.false"
        return try env.internExpr(.const(name: name, levels: []), budget: &budget)
    }
}
