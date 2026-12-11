internal import FormalSupport

extension LeanChecker {
    /// Clears per-declaration WHNF, type-inference, and union-find caches when reclaiming scratch nodes.
    mutating func clearCaches() {
        whnfCache.removeAll(keepingCapacity: true)
        whnfCoreCache.removeAll(keepingCapacity: true)
        inferCache.removeAll(keepingCapacity: true)
        equivParent.removeAll(keepingCapacity: true)
        failedDefEq.removeAll(keepingCapacity: true)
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

    /// Records two expression IDs as definitionally equal in the per-declaration union-find.
    mutating func equivUnion(_ a: Int, _ b: Int) {
        let ra = equivFind(a)
        let rb = equivFind(b)
        if ra != rb {
            equivParent[ra] = rb
        }
    }
}
