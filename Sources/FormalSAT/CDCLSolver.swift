public import FormalSupport

/// Pure-Swift, strictly iterative 2-Watched-Literal CDCL SAT solver (ADR-0003, Roadmap 0026).
///
/// Features 1-UIP conflict learning, blocking literals in watch lists, VSIDS activity heap,
/// phase saving, Luby restarts, and optional Reverse Unit Propagation (RUP) proof logging.
public struct CDCLSolver: Sendable {
    struct Clause: Sendable {
        var lits: [SATLiteral]
        var isLearnt: Bool
    }

    struct Watch: Sendable {
        var clauseIndex: Int
        var blocker: SATLiteral
    }

    var variableCount = 0
    var clauses: [Clause] = []
    var watches: [[Watch]] = []
    /// Assignment per variable: `0` = unassigned, `1` = true, `-1` = false.
    var values: [Int8] = []
    var savedPhase: [Bool] = []
    var level: [Int] = []
    /// Reason clause index (`-1` for decision or top-level unit).
    var reason: [Int] = []
    var trail: [SATLiteral] = []
    var trailLim: [Int] = []
    var propHead = 0
    var seen: [UInt32] = []
    var seenEpoch: UInt32 = 1
    var heap = VSIDSHeap()
    var ok = true
    var recordProof: Bool
    var rupProof: [[SATLiteral]] = []

    public init(recordProof: Bool = false) {
        self.recordProof = recordProof
    }

    /// @fc:proof realizes smt2:clampedBackjumpLevel
    /// @fc:spec requires: decisionLevel >= 0
    /// @fc:spec requires: candidate >= 0
    /// @fc:spec ensures: result >= 0
    /// @fc:spec ensures: result <= decisionLevel
    /// @fc:spec ensures: result <= candidate
    public static func clampedBackjumpLevel(candidate: Int, decisionLevel: Int) -> Int {
        candidate < decisionLevel ? candidate : decisionLevel
    }

    /// @fc:proof realizes smt2:secondWatchIndex
    /// @fc:spec requires: litCount >= 2
    /// @fc:spec ensures: result == 1
    /// @fc:spec ensures: result < litCount
    public static func secondWatchIndex(litCount: Int) -> Int {
        1
    }

    /// Allocates and returns a fresh propositional variable ID (`0 ..< variableCount`).
    public mutating func newVariable() -> Int {
        let v = variableCount
        variableCount += 1
        values.append(0)
        savedPhase.append(false)
        level.append(0)
        reason.append(-1)
        seen.append(0)
        watches.append([])
        watches.append([])
        heap.ensureVariable(v)
        return v
    }

    /// Ensures variables up to `v` exist.
    public mutating func ensureVariable(_ v: Int) {
        while variableCount <= v { _ = newVariable() }
    }

    /// Adds a CNF clause to the solver. Returns `false` immediately if a level-0 contradiction occurs.
    @discardableResult
    public mutating func addClause(_ rawLits: [SATLiteral]) -> Bool {
        if !ok { return false }
        var lits: [SATLiteral] = []
        lits.reserveCapacity(rawLits.count)
        for lit in rawLits {
            ensureVariable(lit.variable)
            let val = literalValue(lit)
            if val == 1 { return true }
            if val == -1 { continue }
            lits.append(lit)
        }
        if lits.count > 1 {
            lits.sort()
            var writeIdx = 0
            for i in 0 ..< lits.count {
                if writeIdx > 0 && lits[i] == lits[writeIdx - 1] { continue }
                if writeIdx > 0 && lits[i] == lits[writeIdx - 1].negated { return true }
                lits[writeIdx] = lits[i]
                writeIdx += 1
            }
            lits.removeLast(lits.count - writeIdx)
        }
        if lits.isEmpty {
            ok = false
            if recordProof { rupProof.append([]) }
            return false
        }
        if lits.count == 1 {
            if !enqueue(lits[0], fromClause: -1) {
                ok = false
                if recordProof { rupProof.append([]) }
                return false
            }
            if propagate() != -1 {
                ok = false
                if recordProof { rupProof.append([]) }
                return false
            }
            return true
        }
        _ = attachClause(lits, isLearnt: false)
        return true
    }

    /// Solves the current CNF formula under a bounded ``Budget``.
    public mutating func solve(budget: inout Budget) throws(SATError) -> SATResult {
        if !ok {
            return .unsat(rupProof: rupProof)
        }
        if propagate() != -1 {
            ok = false
            if recordProof { rupProof.append([]) }
            return .unsat(rupProof: rupProof)
        }
        var conflicts = 0
        var restartStep = 1
        var nextRestart = 100

        while true {
            do { try budget.consumeSteps(operation: "CDCLSolver.solve") } catch { throw .limit(error) }
            let conflictIdx = propagate()
            if conflictIdx != -1 {
                conflicts += 1
                if decisionLevel == 0 {
                    ok = false
                    if recordProof { rupProof.append([]) }
                    return .unsat(rupProof: rupProof)
                }
                let (learnt, backtrackLevel) = analyzeConflict(conflictIdx)
                if recordProof { rupProof.append(learnt) }
                backtrack(to: backtrackLevel)
                if learnt.count == 1 {
                    _ = enqueue(learnt[0], fromClause: -1)
                } else {
                    let cid = attachClause(learnt, isLearnt: true)
                    _ = enqueue(learnt[0], fromClause: cid)
                }
                heap.decay()
                if conflicts >= nextRestart {
                    backtrack(to: 0)
                    restartStep += 1
                    nextRestart = conflicts + 100 * luby(restartStep)
                }
            } else {
                guard let decisionVar = pickBranchVariable() else {
                    let model = values.map { $0 == 1 }
                    return .sat(model: model)
                }
                trailLim.append(trail.count)
                let decisionLit = SATLiteral(variable: decisionVar, isNegated: !savedPhase[decisionVar])
                _ = enqueue(decisionLit, fromClause: -1)
            }
        }
    }

    @inline(__always)
    var decisionLevel: Int { trailLim.count }

    @inline(__always)
    func literalValue(_ lit: SATLiteral) -> Int8 {
        let v = values[lit.variable]
        return lit.isNegated ? -v : v
    }

    @discardableResult
    mutating func enqueue(_ lit: SATLiteral, fromClause: Int) -> Bool {
        let val = literalValue(lit)
        if val != 0 { return val == 1 }
        let v = lit.variable
        values[v] = lit.isNegated ? -1 : 1
        savedPhase[v] = !lit.isNegated
        level[v] = decisionLevel
        reason[v] = fromClause
        trail.append(lit)
        return true
    }

    mutating func attachClause(_ lits: [SATLiteral], isLearnt: Bool) -> Int {
        let cid = clauses.count
        clauses.append(Clause(lits: lits, isLearnt: isLearnt))
        watches[lits[0].negated.index].append(Watch(clauseIndex: cid, blocker: lits[1]))
        watches[lits[1].negated.index].append(Watch(clauseIndex: cid, blocker: lits[0]))
        return cid
    }

    mutating func backtrack(to targetLevel: Int) {
        guard decisionLevel > targetLevel else { return }
        let stop = trailLim[targetLevel]
        for idx in stride(from: trail.count - 1, through: stop, by: -1) {
            let v = trail[idx].variable
            values[v] = 0
            reason[v] = -1
            heap.insert(v)
        }
        trail.removeLast(trail.count - stop)
        trailLim.removeLast(trailLim.count - targetLevel)
        propHead = trail.count
    }

    private mutating func pickBranchVariable() -> Int? {
        while let v = heap.popMax() {
            if values[v] == 0 { return v }
        }
        return nil
    }

    private func luby(_ index: Int) -> Int {
        var i = index
        var size = 1
        while size < i + 1 { size = (size << 1) + 1 }
        while size - 1 != i {
            size >>= 1
            if i >= size { i -= size }
        }
        return (size + 1) >> 1
    }
}
