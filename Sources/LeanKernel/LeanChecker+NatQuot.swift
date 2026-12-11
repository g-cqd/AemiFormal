internal import FormalSupport

extension LeanChecker {
    /// Returns `true` for all 14 binary `Nat` kernel primitives supported in Lean 4.21 `reduce_nat`.
    static func isBinaryNatOp(_ name: String) -> Bool {
        switch name {
            case "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
                "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight":
                return true
            default:
                return false
        }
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
            case "Nat.pow":
                guard let res = a.pow(b) else { return nil }
                return try env.internExpr(.litNat(res), budget: &budget)
            case "Nat.gcd":
                return try env.internExpr(.litNat(a.gcd(b)), budget: &budget)
            case "Nat.div":
                return try env.internExpr(.litNat(a.divMod(b).quotient), budget: &budget)
            case "Nat.mod":
                return try env.internExpr(.litNat(a.divMod(b).remainder), budget: &budget)
            case "Nat.beq":
                return try boolConst(a == b)
            case "Nat.ble":
                return try boolConst(a <= b)
            case "Nat.land":
                return try env.internExpr(.litNat(a.land(b)), budget: &budget)
            case "Nat.lor":
                return try env.internExpr(.litNat(a.lor(b)), budget: &budget)
            case "Nat.xor":
                return try env.internExpr(.litNat(a.xor(b)), budget: &budget)
            case "Nat.shiftLeft":
                guard let res = a.shiftLeft(b) else { return nil }
                return try env.internExpr(.litNat(res), budget: &budget)
            case "Nat.shiftRight":
                return try env.internExpr(.litNat(a.shiftRight(b)), budget: &budget)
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

    /// Expands a string literal into Lean 4's `String.mk (List.cons (Char.ofNat c₀) ... List.nil)` form.
    mutating func stringLitToCtor(_ text: String) throws(LeanError) -> Int {
        let charConst = try env.internExpr(.const(name: "Char", levels: []), budget: &budget)
        let nilConst = try env.internExpr(.const(name: "List.nil", levels: [0]), budget: &budget)
        var listExpr = try env.internExpr(.app(fn: nilConst, arg: charConst), budget: &budget)
        let consConst = try env.internExpr(.const(name: "List.cons", levels: [0]), budget: &budget)
        let consChar = try env.internExpr(.app(fn: consConst, arg: charConst), budget: &budget)
        let charOfNat = try env.internExpr(.const(name: "Char.ofNat", levels: []), budget: &budget)

        for scalar in text.unicodeScalars.reversed() {
            let codeLit = try env.internExpr(.litNat(BigNat(UInt64(scalar.value))), budget: &budget)
            let ch = try env.internExpr(.app(fn: charOfNat, arg: codeLit), budget: &budget)
            let consHead = try env.internExpr(.app(fn: consChar, arg: ch), budget: &budget)
            listExpr = try env.internExpr(.app(fn: consHead, arg: listExpr), budget: &budget)
        }
        let stringMk = try env.internExpr(.const(name: "String.mk", levels: []), budget: &budget)
        return try env.internExpr(.app(fn: stringMk, arg: listExpr), budget: &budget)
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

    private mutating func boolConst(_ value: Bool) throws(LeanError) -> Int {
        let name = value ? "Bool.true" : "Bool.false"
        return try env.internExpr(.const(name: name, levels: []), budget: &budget)
    }
}
