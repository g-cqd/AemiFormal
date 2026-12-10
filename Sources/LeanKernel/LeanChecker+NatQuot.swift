internal import FormalSupport

extension LeanChecker {
    /// Returns `true` for binary `Nat` kernel primitives supported in `O(1)` by `whnf`.
    static func isBinaryNatOp(_ name: String) -> Bool {
        name == "Nat.add" || name == "Nat.sub" || name == "Nat.mul" || name == "Nat.div" || name == "Nat.mod"
            || name == "Nat.beq" || name == "Nat.ble"
    }

    /// Evaluates a binary `Nat` kernel primitive on already-reduced `BigNat` operands (strictly non-recursive).
    mutating func evalBinaryNatOp(_ name: String, lhs a: BigNat, rhs b: BigNat) throws(LeanError) -> Int? {
        switch name {
            case "Nat.add":
                return try env.internExpr(.litNat(a.add(b)), budget: &budget)
            case "Nat.sub":
                return try env.internExpr(.litNat(a.sub(b)), budget: &budget)
            case "Nat.mul":
                return try env.internExpr(.litNat(a.mul(b)), budget: &budget)
            case "Nat.div":
                return try env.internExpr(.litNat(a.divMod(b).quotient), budget: &budget)
            case "Nat.mod":
                return try env.internExpr(.litNat(a.divMod(b).remainder), budget: &budget)
            case "Nat.beq":
                return try boolConst(a == b)
            case "Nat.ble":
                return try boolConst(a <= b)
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

    /// Non-recursive K-recursor reduction (`k: true`, e.g. `Eq.rec`) on direct syntactic proof terms
    /// whose major premise has a directly known type with matching parameter/index arguments.
    mutating func applyKRuleDirect(
        _ rec: LeanDeclaration.RecursorInfo,
        levels: [Int],
        forwardArgs: [Int],
        majorExpr: Int
    ) throws(LeanError) -> Int? {
        guard rec.isK, rec.rules.count == 1, let ruleRHS = rec.rules.values.first else { return nil }
        guard case .fvar(_, _, let majorType) = try env.expr(majorExpr) else { return nil }
        let (typeHead, typeArgs) = try collectAppSpine(majorType)
        guard case .const(let headName, _) = try env.expr(typeHead),
            headName == rec.inductiveName,
            rec.numParams == 2, rec.numIndices == 1, typeArgs.count == 3,
            typeArgs[1] == typeArgs[2]
        else { return nil }

        var result = try instantiateDecl(ruleRHS, params: rec.levelParams, levels: levels)
        let prefixCount = rec.numParams + rec.numMotives + rec.numMinors
        for arg in forwardArgs[0 ..< prefixCount] {
            result = try env.internExpr(.app(fn: result, arg: arg), budget: &budget)
        }
        return result
    }

    mutating func applyRecursorRule(
        _ rec: LeanDeclaration.RecursorInfo,
        levels: [Int],
        forwardArgs: [Int],
        reducedMajor: Int
    ) throws(LeanError) -> Int? {
        if rec.isK,
            let kReduced = try applyKRuleDirect(rec, levels: levels, forwardArgs: forwardArgs, majorExpr: reducedMajor)
        {
            return kReduced
        }
        let majorExpanded: Int
        if case .litNat(let n) = try env.expr(reducedMajor) {
            majorExpanded = try natLitToCtor(n)
        } else {
            majorExpanded = reducedMajor
        }
        let (ctorHead, ctorArgs) = try collectAppSpine(majorExpanded)
        guard case .const(let ctorName, _) = try env.expr(ctorHead),
            case .constructor(let ctorInfo) = env.declarations[ctorName],
            let ruleRHS = rec.rules[ctorName],
            ctorArgs.count == ctorInfo.numParams + ctorInfo.numFields
        else { return nil }
        var result = try instantiateDecl(ruleRHS, params: rec.levelParams, levels: levels)
        let prefixCount = rec.numParams + rec.numMotives + rec.numMinors
        for arg in forwardArgs[0 ..< prefixCount] {
            result = try env.internExpr(.app(fn: result, arg: arg), budget: &budget)
        }
        for field in ctorArgs[ctorInfo.numParams...] {
            result = try env.internExpr(.app(fn: result, arg: field), budget: &budget)
        }
        return result
    }

    private mutating func boolConst(_ value: Bool) throws(LeanError) -> Int {
        let name = value ? "Bool.true" : "Bool.false"
        return try env.internExpr(.const(name: name, levels: []), budget: &budget)
    }
}
