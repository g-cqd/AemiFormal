internal import FormalSupport

extension LeanChecker {
    /// Pre-verifies binary `Nat.*` declarations at admission time using **exact canonical definition
    /// pinning** (zero sampling — closes Report #17 `q5-Nat.add-correct-up-to-3-False`).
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
                natOpAccelCache[name] = try matchesCanonicalNatDefinition(name, value: val)
            default:
                natOpAccelCache[name] = false
        }
    }

    func canAccelerateNatOp(_ name: String) throws(LeanError) -> Bool {
        if let cached = natOpAccelCache[name] { return cached }
        guard case .axiom(_, let params, _) = env.declarations[name], params.isEmpty else { return false }
        return try isCanonicalNatStructural()
    }

    private mutating func matchesCanonicalNatDefinition(_ name: String, value: Int) throws(LeanError) -> Bool {
        guard case .recursor = env.declarations["Nat.rec"] else { return false }
        let lvl1 = try env.internLevel(.succ(0), budget: &budget)
        let natC = try env.internExpr(.const(name: "Nat", levels: []), budget: &budget)
        let recC = try env.internExpr(.const(name: "Nat.rec", levels: [lvl1]), budget: &budget)
        let motive = try env.internExpr(.lam(name: "_", domain: natC, body: natC, info: .default), budget: &budget)
        switch name {
            case "Nat.add": return try matchesCanonicalNatAdd(value: value, natC: natC, recC: recC, motive: motive)
            case "Nat.mul": return try matchesCanonicalNatMul(value: value, natC: natC, recC: recC, motive: motive)
            case "Nat.sub": return try matchesCanonicalNatSub(value: value, natC: natC, recC: recC, motive: motive)
            default: return false
        }
    }

    private mutating func wrapNatBinLam(_ body: Int, natC: Int) throws(LeanError) -> Int {
        let inner = try env.internExpr(.lam(name: "b", domain: natC, body: body, info: .default), budget: &budget)
        return try env.internExpr(.lam(name: "a", domain: natC, body: inner, info: .default), budget: &budget)
    }

    private mutating func matchesCanonicalNatAdd(value: Int, natC: Int, recC: Int, motive: Int) throws(LeanError)
        -> Bool
    {
        let succC = try env.internExpr(.const(name: "Nat.succ", levels: []), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b1 = try env.internExpr(.bvar(1), budget: &budget)
        let step = try wrapNatBinLam(try env.internExpr(.app(fn: succC, arg: b0), budget: &budget), natC: natC)
        let canonB = try wrapNatBinLam(try applyArgs(recC, args: [motive, b1, step, b0]), natC: natC)
        if try isDefEq(value, canonB) { return true }
        let canonA = try wrapNatBinLam(try applyArgs(recC, args: [motive, b0, step, b1]), natC: natC)
        return try isDefEq(value, canonA)
    }

    private mutating func matchesCanonicalNatMul(value: Int, natC: Int, recC: Int, motive: Int) throws(LeanError)
        -> Bool
    {
        guard natOpAccelCache["Nat.add"] == true else { return false }
        let zeroC = try env.internExpr(.const(name: "Nat.zero", levels: []), budget: &budget)
        let addC = try env.internExpr(.const(name: "Nat.add", levels: []), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b3 = try env.internExpr(.bvar(3), budget: &budget)
        let step = try wrapNatBinLam(try applyArgs(addC, args: [b0, b3]), natC: natC)
        let canon = try wrapNatBinLam(try applyArgs(recC, args: [motive, zeroC, step, b0]), natC: natC)
        return try isDefEq(value, canon)
    }

    private mutating func matchesCanonicalNatSub(value: Int, natC: Int, recC: Int, motive: Int) throws(LeanError)
        -> Bool
    {
        guard case .definition(_, let pParams, _, let predVal) = env.declarations["Nat.pred"],
            pParams.isEmpty
        else { return false }
        let zeroC = try env.internExpr(.const(name: "Nat.zero", levels: []), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b1 = try env.internExpr(.bvar(1), budget: &budget)
        let predStep = try wrapNatBinLam(b1, natC: natC)
        let canonPred = try env.internExpr(
            .lam(
                name: "n",
                domain: natC,
                body: try applyArgs(recC, args: [motive, zeroC, predStep, b0]),
                info: .default
            ),
            budget: &budget
        )
        guard try isDefEq(predVal, canonPred) else { return false }
        let predC = try env.internExpr(.const(name: "Nat.pred", levels: []), budget: &budget)
        let step = try wrapNatBinLam(try env.internExpr(.app(fn: predC, arg: b0), budget: &budget), natC: natC)
        let canon = try wrapNatBinLam(try applyArgs(recC, args: [motive, b1, step, b0]), natC: natC)
        return try isDefEq(value, canon)
    }
}
