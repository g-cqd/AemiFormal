internal import FormalSupport

extension LeanChecker {
    /// Clears per-declaration WHNF, type-inference, and union-find caches when reclaiming scratch nodes.
    mutating func clearCaches() {
        if !whnfCache.isEmpty { whnfCache.removeAll(keepingCapacity: true) }
        if !whnfCoreCache.isEmpty { whnfCoreCache.removeAll(keepingCapacity: true) }
        if !inferCache.isEmpty { inferCache.removeAll(keepingCapacity: true) }
        if !equivParent.isEmpty { equivParent.removeAll(keepingCapacity: true) }
        if !failedDefEq.isEmpty { failedDefEq.removeAll(keepingCapacity: true) }
    }

    @inline(__always)
    static func pairKey(_ a: Int, _ b: Int) -> UInt64 {
        let lo = UInt32(truncatingIfNeeded: min(a, b))
        let hi = UInt32(truncatingIfNeeded: max(a, b))
        return (UInt64(hi) << 32) | UInt64(lo)
    }

    /// Iterative path-halving union-find lookup for proven definitional equivalences (`EquivManager`).
    mutating func equivFind(_ id: Int) -> Int {
        guard var cur = equivParent[id] else { return id }
        var root = cur
        while let next = equivParent[root], next != root {
            root = next
        }
        var node = id
        while let parent = equivParent[node], parent != root {
            equivParent[node] = root
            node = parent
        }
        cur = root
        return cur
    }

    /// Reduces `exprID` to WHNF and fetches its `LeanExpr` safely after any `env` scratch mutation.
    @inline(__always)
    mutating func whnfExpr(_ exprID: Int) throws(LeanError) -> LeanExpr {
        let reduced = try whnf(exprID)
        return try env.expr(reduced)
    }

    /// Zero-allocation leaf fast path for fvars and monomorphic constants.
    @inline(__always)
    func quickLeafType(_ exprID: Int) throws(LeanError) -> Int? {
        switch try env.expr(exprID) {
            case .fvar(_, _, let type): return type
            case .const(let name, let levels) where levels.isEmpty:
                if let decl = env.fastDecl(forExpr: exprID, name: name), decl.levelParams.isEmpty { return decl.type }
                return nil
            default: return nil
        }
    }

    /// Records two expression IDs as definitionally equal in the per-declaration union-find.
    mutating func equivUnion(_ a: Int, _ b: Int) {
        let ra = equivFind(a)
        let rb = equivFind(b)
        if ra != rb {
            equivParent[ra] = rb
        }
    }
}
