internal import FormalSupport

extension LeanChecker {
    private struct BacktrackPoint {
        let savedWorklist: [(Int, Int)]
        let fallbackPair: (Int, Int)
    }

    /// Classifies which side to δ-unfold in Lean 4's lazy-delta equality (`1` = lhs, `2` = rhs, `0` = equal height).
    ///
    /// @fc:proof realizes smt2:deltaUnfoldSide
    /// @fc:spec ensures: result >= 0
    /// @fc:spec ensures: result <= 2
    /// @fc:spec ensures: implies(lhsHeight > rhsHeight, result == 1)
    /// @fc:spec ensures: implies(rhsHeight > lhsHeight, result == 2)
    /// @fc:spec ensures: implies(lhsHeight == rhsHeight, result == 0)
    static func deltaUnfoldSide(lhsHeight: Int32, rhsHeight: Int32) -> Int {
        if lhsHeight > rhsHeight { return 1 }
        if rhsHeight > lhsHeight { return 2 }
        return 0
    }

    /// Iteratively checks definitional equality using Lean 4's lazy-delta strategy (matching
    /// `whnfCore` heads by `ReducibilityHints` height with iterative backtracking before unfolding
    /// identical heads), η-conversion, structure η, proof irrelevance, and `EquivManager`.
    public mutating func isDefEq(_ lhsID: Int, _ rhsID: Int) throws(LeanError) -> Bool {
        if lhsID == rhsID || equivFind(lhsID) == equivFind(rhsID) { return true }
        let topKey = Self.pairKey(lhsID, rhsID)
        if failedDefEq.contains(topKey) { return false }
        var worklist: [(Int, Int)] = [(lhsID, rhsID)]
        var backtracks: [BacktrackPoint] = []

        while let (rawA, rawB) = worklist.popLast() {
            do {
                try budget.consumeSteps(operation: "LeanChecker.isDefEq")
                try budget.checkDepth(worklist.count + backtracks.count, operation: "LeanChecker.isDefEq")
            } catch { throw .limit(error) }

            if rawA == rawB || equivFind(rawA) == equivFind(rawB) { continue }
            var a = try whnfCore(rawA)
            var b = try whnfCore(rawB)
            if try lazyDeltaReduce(&a, &b, worklist: &worklist, backtracks: &backtracks) { continue }
            if try stepDefEq(a, b, worklist: &worklist) { continue }
            if try tryEtaStruct(a, b, worklist: &worklist) { continue }
            if try tryEtaStruct(b, a, worklist: &worklist) { continue }
            if try tryUnitLikeEta(a, b, worklist: &worklist) { continue }
            let fullA = try whnf(a)
            let fullB = try whnf(b)
            if fullA != a || fullB != b {
                worklist.append((fullA, fullB))
                continue
            }
            if let bt = backtracks.popLast() {
                worklist = bt.savedWorklist
                worklist.append(bt.fallbackPair)
                continue
            }
            failedDefEq.insert(topKey)
            return false
        }
        equivUnion(lhsID, rhsID)
        return true
    }

    private mutating func lazyDeltaReduce(
        _ a: inout Int,
        _ b: inout Int,
        worklist: inout [(Int, Int)],
        backtracks: inout [BacktrackPoint]
    ) throws(LeanError) -> Bool {
        while true {
            if a == b || equivFind(a) == equivFind(b) { return true }
            if try samePropType(a, b, worklist: &worklist) { return true }
            let infoA = try deltaHeadInfo(a)
            let infoB = try deltaHeadInfo(b)
            if let da = infoA, let db = infoB {
                if leanExactStringEquals(da.name, db.name), da.args.count == db.args.count,
                    try levelsEquiv(da.levels, db.levels)
                {
                    if backtracks.count < 8,
                        let ua = try unfoldDefinitionStep(a), let ub = try unfoldDefinitionStep(b)
                    {
                        backtracks.append(BacktrackPoint(savedWorklist: worklist, fallbackPair: (ua, ub)))
                    }
                    for (x, y) in zip(da.args, db.args) { worklist.append((x, y)) }
                    return true
                }
                if try stepBothDelta(&a, &b, da: da, db: db) { continue }
            } else if infoA != nil, let ua = try unfoldDefinitionStep(a) {
                a = try whnfCore(ua)
                continue
            } else if infoB != nil, let ub = try unfoldDefinitionStep(b) {
                b = try whnfCore(ub)
                continue
            }
            return false
        }
    }

    private mutating func stepBothDelta(
        _ a: inout Int,
        _ b: inout Int,
        da: DeltaHeadInfo,
        db: DeltaHeadInfo
    ) throws(LeanError) -> Bool {
        let side = Self.deltaUnfoldSide(lhsHeight: da.height, rhsHeight: db.height)
        if side == 1, let ua = try unfoldDefinitionStep(a) {
            a = try whnfCore(ua)
            return true
        }
        if side == 2, let ub = try unfoldDefinitionStep(b) {
            b = try whnfCore(ub)
            return true
        }
        var progressed = false
        if let ua = try unfoldDefinitionStep(a) {
            a = try whnfCore(ua)
            progressed = true
        }
        if let ub = try unfoldDefinitionStep(b) {
            b = try whnfCore(ub)
            progressed = true
        }
        return progressed
    }

    private mutating func matchNatLit(
        _ n: BigNat,
        against other: Int,
        worklist: inout [(Int, Int)]
    ) throws(LeanError) -> Bool {
        if n.isZero {
            if case .const(let name, let lvls) = try env.expr(other), name == "Nat.zero", lvls.isEmpty {
                return true
            }
            return false
        }
        if case .app(let fn, let pred) = try env.expr(other),
            case .const(let name, let lvls) = try env.expr(fn), name == "Nat.succ", lvls.isEmpty
        {
            let predLit = try env.internExpr(.litNat(n.pred()), budget: &budget)
            worklist.append((predLit, pred))
            return true
        }
        return false
    }

    private mutating func matchStringLit(
        _ text: String,
        against other: Int,
        worklist: inout [(Int, Int)]
    ) throws(LeanError) -> Bool {
        guard case .app(let fn, _) = try env.expr(other),
            case .const(let name, let lvls) = try env.expr(fn), name == "String.mk", lvls.isEmpty
        else { return false }
        worklist.append((try stringLitToCtor(text), other))
        return true
    }

    private mutating func levelsEquiv(_ l1: [Int], _ l2: [Int]) throws(LeanError) -> Bool {
        guard l1.count == l2.count else { return false }
        for (a, b) in zip(l1, l2) {
            if a != b, !(try env.isLevelEquiv(a, b, budget: &budget)) { return false }
        }
        return true
    }

    /// Matches two `.app` spines only when their heads and arities agree (letting mismatched spines
    /// such as `f s` vs `Prod.mk (f s).0 (f s).1` fall through to structure-η and unit-η).
    private mutating func matchAppSpines(_ a: Int, _ b: Int, worklist: inout [(Int, Int)]) throws(LeanError) -> Bool {
        let (headA, argsA) = try collectAppSpine(a)
        let (headB, argsB) = try collectAppSpine(b)
        guard argsA.count == argsB.count else { return false }
        switch (try env.expr(headA), try env.expr(headB)) {
            case (.const(let n1, let l1), .const(let n2, let l2)):
                guard leanExactStringEquals(n1, n2), try levelsEquiv(l1, l2) else { return false }
            case (.fvar(let i, _, _), .fvar(let j, _, _)):
                guard i == j else { return false }
            case (.bvar(let i), .bvar(let j)):
                guard i == j else { return false }
            case (.proj(let t1, let i1, let s1), .proj(let t2, let i2, let s2)):
                guard leanExactStringEquals(t1, t2) && i1 == i2 else { return false }
                worklist.append((s1, s2))
            default:
                return false
        }
        for (x, y) in zip(argsA, argsB) { worklist.append((x, y)) }
        return true
    }

    private mutating func pushBinderPair(
        name: String,
        d1: Int,
        b1: Int,
        d2: Int,
        b2: Int,
        worklist: inout [(Int, Int)]
    ) throws(LeanError) {
        let fvar = try env.freshFVar(name: name, type: d1, budget: &budget)
        let i1 = try env.instantiate(b1, with: fvar, budget: &budget)
        let i2 = try env.instantiate(b2, with: fvar, budget: &budget)
        worklist.append((i1, i2))
        worklist.append((d1, d2))
    }

    private mutating func stepDefEq(_ a: Int, _ b: Int, worklist: inout [(Int, Int)]) throws(LeanError) -> Bool {
        switch (try env.expr(a), try env.expr(b)) {
            case (.bvar(let i), .bvar(let j)): return i == j
            case (.fvar(let i, _, _), .fvar(let j, _, _)): return i == j
            case (.litNat(let n1), .litNat(let n2)): return n1 == n2
            case (.litNat(let n), _): return try matchNatLit(n, against: b, worklist: &worklist)
            case (_, .litNat(let n)): return try matchNatLit(n, against: a, worklist: &worklist)
            case (.litStr(let s1), .litStr(let s2)): return leanExactStringEquals(s1, s2)
            case (.litStr(let s), _): return try matchStringLit(s, against: b, worklist: &worklist)
            case (_, .litStr(let s)): return try matchStringLit(s, against: a, worklist: &worklist)
            case (.sort(let l1), .sort(let l2)): return try env.isLevelEquiv(l1, l2, budget: &budget)
            case (.const(let n1, let l1), .const(let n2, let l2)):
                guard leanExactStringEquals(n1, n2) else { return false }
                return try levelsEquiv(l1, l2)
            case (.app, .app):
                return try matchAppSpines(a, b, worklist: &worklist)
            case (.lam(let name, let d1, let b1, _), .lam(_, let d2, let b2, _)),
                (.forallE(let name, let d1, let b1, _), .forallE(_, let d2, let b2, _)):
                try pushBinderPair(name: name, d1: d1, b1: b1, d2: d2, b2: b2, worklist: &worklist)
                return true
            case (.lam(let name, let dom, let body, _), _):
                let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
                let rhsApp = try env.internExpr(.app(fn: b, arg: fvar), budget: &budget)
                worklist.append((try env.instantiate(body, with: fvar, budget: &budget), rhsApp))
                return true
            case (_, .lam(let name, let dom, let body, _)):
                let fvar = try env.freshFVar(name: name, type: dom, budget: &budget)
                let lhsApp = try env.internExpr(.app(fn: a, arg: fvar), budget: &budget)
                worklist.append((lhsApp, try env.instantiate(body, with: fvar, budget: &budget)))
                return true
            case (.proj(let t1, let i1, let s1), .proj(let t2, let i2, let s2)):
                guard leanExactStringEquals(t1, t2) && i1 == i2 else { return false }
                worklist.append((s1, s2))
                return true
            default: return false
        }
    }
}
