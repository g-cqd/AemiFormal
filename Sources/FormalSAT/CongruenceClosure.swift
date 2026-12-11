public import FormalSupport

/// Strictly iterative Union-Find + Congruence Closure engine for Equality with Uninterpreted
/// Functions (`QF_UF`, Roadmap 0026).
public struct CongruenceClosure: Sendable {
    private struct AppSignature: Hashable, Sendable {
        var symbol: String
        var argReps: [Int]
    }

    private struct AppRecord: Sendable {
        var id: Int
        var symbol: String
        var args: [Int]
    }

    private var parent: [Int] = []
    private var rank: [UInt8] = []
    /// Lists of application indices whose argument list mentions the representative node.
    private var useList: [[Int]] = []
    private var apps: [AppRecord] = []
    private var lookup: [AppSignature: Int] = [:]
    private var disequalities: [(Int, Int)] = []

    public init() {}

    /// Allocates a fresh equivalence node and returns its ID.
    public mutating func newTerm() -> Int {
        let id = parent.count
        parent.append(id)
        rank.append(0)
        useList.append([])
        return id
    }

    /// Registers an uninterpreted function application `symbol(args...)` and returns its node ID,
    /// propagating any immediate congruence merges.
    public mutating func addApplication(
        symbol: String,
        args: [Int],
        budget: inout Budget
    ) throws(SATError) -> Int {
        let id = newTerm()
        let appIdx = apps.count
        apps.append(AppRecord(id: id, symbol: symbol, args: args))
        let repArgs = args.map { find($0) }
        let sig = AppSignature(symbol: symbol, argReps: repArgs)
        for rep in Set(repArgs) { useList[rep].append(appIdx) }
        if let existing = lookup[sig] {
            try merge(id, existing, budget: &budget)
        } else {
            lookup[sig] = id
        }
        return id
    }

    /// Iterative path-halving `find`.
    public mutating func find(_ x: Int) -> Int {
        var cur = x
        while parent[cur] != cur {
            let p = parent[cur]
            parent[cur] = parent[p]
            cur = p
        }
        return cur
    }

    /// Non-mutating `find` for read-only equality/consistency queries.
    public func root(of x: Int) -> Int {
        var cur = x
        while parent[cur] != cur { cur = parent[cur] }
        return cur
    }

    /// Returns `true` iff `a` and `b` are currently congruent.
    public func areEqual(_ a: Int, _ b: Int) -> Bool {
        root(of: a) == root(of: b)
    }

    /// Records a disequality constraint `a != b`.
    public mutating func assertDisequal(_ a: Int, _ b: Int) {
        disequalities.append((a, b))
    }

    /// Returns `false` if any recorded disequality `a != b` has been violated by equality/congruence.
    public func isConsistent() -> Bool {
        for (a, b) in disequalities where root(of: a) == root(of: b) {
            return false
        }
        return true
    }

    /// Merges the equivalence classes of `a` and `b` and iteratively propagates congruence closure.
    public mutating func merge(_ a: Int, _ b: Int, budget: inout Budget) throws(SATError) {
        var pending: [(Int, Int)] = [(a, b)]
        while let (x, y) = pending.popLast() {
            do { try budget.consumeSteps(operation: "CongruenceClosure.merge") } catch { throw .limit(error) }
            let rx = find(x)
            let ry = find(y)
            if rx == ry { continue }

            // Union by rank; keep `keep` as the new representative and move `drop`'s useList into `keep`.
            let (keep, drop) = rank[rx] >= rank[ry] ? (rx, ry) : (ry, rx)
            parent[drop] = keep
            if rank[keep] == rank[drop] { rank[keep] &+= 1 }

            let movedApps = useList[drop]
            useList[drop] = []
            for appIdx in movedApps {
                let rec = apps[appIdx]
                let sig = AppSignature(symbol: rec.symbol, argReps: rec.args.map { find($0) })
                if let existing = lookup[sig] {
                    if find(existing) != find(rec.id) {
                        pending.append((rec.id, existing))
                    }
                } else {
                    lookup[sig] = rec.id
                }
                useList[keep].append(appIdx)
            }
        }
    }
}
