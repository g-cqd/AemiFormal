public import FormalSupport

/// Strictly iterative Tarjan strongly-connected-component decomposition (Roadmaps 0016 & 0035).
///
/// Uses explicit work stacks and respects ``Budget`` (ADR-0003: zero recursion).
public enum TarjanSCC {
    private struct Frame {
        let node: Int
        var edgeIndex: Int
    }

    /// Computes `min(a, b)` for non-negative Tarjan lowlink indices (verified by `fcheck verify`).
    /// @fc:proof realizes smt2:minLowLink
    /// @fc:spec requires: a >= 0
    /// @fc:spec requires: b >= 0
    /// @fc:spec ensures: result <= a
    /// @fc:spec ensures: result <= b
    /// @fc:spec ensures: result == a || result == b
    public static func minLowLink(_ a: Int, _ b: Int) -> Int {
        if a <= b { return a }
        return b
    }

    /// Computes all strongly connected components of a directed graph `adjacency` (`0 ..< n`)
    /// in reverse topological order (sink SCCs first).
    public static func components(
        adjacency: [[Int]],
        budget: inout Budget
    ) throws(LimitError) -> [[Int]] {
        let count = adjacency.count
        var indices = [Int](repeating: -1, count: count)
        var lowLink = [Int](repeating: 0, count: count)
        var onStack = [Bool](repeating: false, count: count)
        var tarjanStack: [Int] = []
        var callStack: [Frame] = []
        var nextIndex = 0
        var result: [[Int]] = []

        for root in 0 ..< count where indices[root] == -1 {
            indices[root] = nextIndex
            lowLink[root] = nextIndex
            nextIndex += 1
            tarjanStack.append(root)
            onStack[root] = true
            callStack.append(Frame(node: root, edgeIndex: 0))

            while !callStack.isEmpty {
                try budget.consumeSteps(operation: "TarjanSCC.components")
                try budget.checkDepth(callStack.count, operation: "TarjanSCC.components")
                let topIdx = callStack.count - 1
                let u = callStack[topIdx].node
                let edgeIdx = callStack[topIdx].edgeIndex
                let neighbors = adjacency[u]

                if edgeIdx < neighbors.count {
                    callStack[topIdx].edgeIndex = edgeIdx + 1
                    let v = neighbors[edgeIdx]
                    guard v >= 0, v < count else { continue }
                    if indices[v] == -1 {
                        indices[v] = nextIndex
                        lowLink[v] = nextIndex
                        nextIndex += 1
                        tarjanStack.append(v)
                        onStack[v] = true
                        callStack.append(Frame(node: v, edgeIndex: 0))
                    } else if onStack[v] {
                        lowLink[u] = minLowLink(lowLink[u], indices[v])
                    }
                } else {
                    callStack.removeLast()
                    if let parentIdx = callStack.indices.last {
                        let p = callStack[parentIdx].node
                        lowLink[p] = minLowLink(lowLink[p], lowLink[u])
                    }
                    if lowLink[u] == indices[u] {
                        var scc: [Int] = []
                        while let w = tarjanStack.popLast() {
                            onStack[w] = false
                            scc.append(w)
                            if w == u { break }
                        }
                        result.append(scc)
                    }
                }
            }
        }
        return result
    }

    /// Returns `true` iff `scc` contains at least one cycle (either `scc.count > 1` or a self-loop).
    public static func isNonTrivial(_ scc: [Int], adjacency: [[Int]]) -> Bool {
        if scc.count > 1 { return true }
        guard let only = scc.first, only >= 0, only < adjacency.count else { return false }
        return adjacency[only].contains(only)
    }
}
