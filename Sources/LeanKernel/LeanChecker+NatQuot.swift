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
        if case .const(let ctorName, _) = try env.expr(ctorHead),
            case .constructor(let ctorInfo) = env.declarations[ctorName],
            let ruleRHS = rec.rules[ctorName],
            ctorArgs.count == ctorInfo.numParams + ctorInfo.numFields
        {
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
        return try applyStructEtaRecursor(rec, levels: levels, forwardArgs: forwardArgs, reducedMajor: majorExpanded)
    }

    /// Structure η-reduction for recursors (`to_ctor_when_structure`): expands an abstract major premise
    /// of a non-Prop, single-constructor, non-indexed structure into projections `x.0 ... x.{k-1}`.
    private mutating func applyStructEtaRecursor(
        _ rec: LeanDeclaration.RecursorInfo,
        levels: [Int],
        forwardArgs: [Int],
        reducedMajor: Int
    ) throws(LeanError) -> Int? {
        guard case .inductive(let indInfo) = env.declarations[rec.inductiveName],
            indInfo.constructors.count == 1,
            indInfo.numIndices == 0,
            let ctorName = indInfo.constructors.first,
            case .constructor(let ctorInfo) = env.declarations[ctorName],
            let ruleRHS = rec.rules[ctorName]
        else { return nil }

        // Only expand non-Prop structures (preserves Prop projection soundness).
        var typeCur = indInfo.type
        while case .forallE(_, _, let body, _) = try env.expr(typeCur) { typeCur = body }
        if case .sort(let lvl) = try env.expr(typeCur), try env.isLevelEquiv(lvl, 0, budget: &budget) {
            return nil
        }

        // Guard against recursive single-constructor inductives (e.g. Acc) to guarantee termination.
        if try exprMentionsConst(ctorInfo.type, name: indInfo.name, excludingReturnHead: true) {
            return nil
        }

        var result = try instantiateDecl(ruleRHS, params: rec.levelParams, levels: levels)
        let prefixCount = rec.numParams + rec.numMotives + rec.numMinors
        for arg in forwardArgs[0 ..< prefixCount] {
            result = try env.internExpr(.app(fn: result, arg: arg), budget: &budget)
        }
        for i in 0 ..< ctorInfo.numFields {
            let fieldProj = try env.internExpr(
                .proj(typeName: indInfo.name, index: i, structExpr: reducedMajor),
                budget: &budget
            )
            result = try env.internExpr(.app(fn: result, arg: fieldProj), budget: &budget)
        }
        return result
    }

    private func exprMentionsConst(_ exprID: Int, name: String, excludingReturnHead: Bool) throws(LeanError) -> Bool {
        var cur = exprID
        var stack: [Int] = []
        if excludingReturnHead {
            while case .forallE(_, let dom, let body, _) = try env.expr(cur) {
                stack.append(dom)
                cur = body
            }
        } else {
            stack.append(exprID)
        }
        var visited: Set<Int> = []
        while let id = stack.popLast() {
            if !visited.insert(id).inserted { continue }
            switch try env.expr(id) {
                case .const(let n, _): if n == name { return true }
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
                case .proj(_, _, let s): stack.append(s)
                case .bvar, .fvar, .sort, .litNat, .litStr: break
            }
        }
        return false
    }

    private mutating func boolConst(_ value: Bool) throws(LeanError) -> Int {
        let name = value ? "Bool.true" : "Bool.false"
        return try env.internExpr(.const(name: name, levels: []), budget: &budget)
    }
}
