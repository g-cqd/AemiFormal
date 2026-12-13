public import FormalSupport

/// Pure-Swift, strictly iterative 2-Watched-Literal CDCL SAT solver (ADR-0003, Roadmap 0026).
///
/// Features flat contiguous clause literal arena (zero per-clause heap allocations), binary-clause
/// watch fast path (zero clause-arena reads for 2-literal clauses), 1-UIP conflict learning with
/// local clause minimization, VSIDS activity heap, phase saving, Luby restarts, and optional RUP logging.
public struct CDCLSolver: Sendable {
    struct Watch: Sendable {
        /// Encodes `(clauseIndex << 1) | (isBinary ? 1 : 0)` in 4 bytes so `Watch` is exactly 8 bytes!
        var taggedClause: UInt32
        var blocker: SATLiteral

        @inline(__always)
        init(clauseIndex: Int, blocker: SATLiteral, isBinary: Bool) {
            self.taggedClause = (UInt32(clauseIndex) << 1) | (isBinary ? 1 : 0)
            self.blocker = blocker
        }

        @inline(__always) var clauseIndex: Int { Int(taggedClause >> 1) }
        @inline(__always) var isBinary: Bool { (taggedClause & 1) != 0 }
    }

    var variableCount = 0
    /// Flat contiguous literal storage for all clauses (eliminates per-clause heap arrays & ARC traffic).
    var clauseLits: [SATLiteral] = []
    var clauseStart: [Int] = []
    var clauseLen: [Int32] = []
    var clauseLearnt: [Bool] = []
    var clauseLBD: [UInt16] = []
    var learntCount = 0
    var learntLimit = 4000
    var levelMark: [UInt32] = []
    var levelMarkEpoch: UInt32 = 1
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
    /// Verbatim original CNF clauses recorded when `recordProof == true` for independent ``RUPChecker`` validation.
    public private(set) var originalClauses: [[SATLiteral]] = []

    public init(recordProof: Bool = false) {
        self.recordProof = recordProof
        self.clauseLits.reserveCapacity(1024)
        self.clauseStart.reserveCapacity(256)
        self.clauseLen.reserveCapacity(256)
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
        if recordProof { originalClauses.append(rawLits) }
        if !ok { return false }
        guard let lits = simplifyIncomingClause(rawLits) else { return true }
        if lits.isEmpty {
            ok = false
            if recordProof { rupProof.append([]) }
            return false
        }
        if lits.count == 1 {
            if !enqueue(lits[0], fromClause: -1) || propagate() != -1 {
                ok = false
                if recordProof { rupProof.append([]) }
                return false
            }
            return true
        }
        _ = attachClause(lits, isLearnt: false)
        return true
    }

    private mutating func simplifyIncomingClause(_ rawLits: [SATLiteral]) -> [SATLiteral]? {
        var lits: [SATLiteral] = []
        lits.reserveCapacity(rawLits.count)
        for lit in rawLits {
            ensureVariable(lit.variable)
            let val = Self.litValue(lit, in: values)
            if val == 1 { return nil }
            if val == -1 { continue }
            lits.append(lit)
        }
        if lits.count > 1 {
            lits.sort()
            var writeIdx = 0
            for i in 0 ..< lits.count {
                if writeIdx > 0 && lits[i] == lits[writeIdx - 1] { continue }
                if writeIdx > 0 && lits[i] == lits[writeIdx - 1].negated { return nil }
                lits[writeIdx] = lits[i]
                writeIdx += 1
            }
            while lits.count > writeIdx { lits.removeLast() }
        }
        return lits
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
                if trailLim.isEmpty {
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
                    let lbd = computeLBD(learnt)
                    let cid = attachClause(learnt, isLearnt: true, lbd: lbd)
                    _ = enqueue(learnt[0], fromClause: cid)
                }
                heap.decay()
                if conflicts >= nextRestart {
                    if !performRestart(restartStep: restartStep) {
                        return .unsat(rupProof: rupProof)
                    }
                    restartStep += 1
                    nextRestart = conflicts + 100 * Self.luby(restartStep)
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

    /// Zero-copy static literal evaluation taking `borrowing values` so calling from `mutating`
    /// methods never triggers `outlined init with copy of CDCLSolver` (18-array ARC retain/release).
    @inline(__always)
    static func litValue(_ lit: SATLiteral, in values: borrowing [Int8]) -> Int8 {
        let v = values[lit.variable]
        return lit.isNegated ? -v : v
    }

    @inline(__always)
    func literalValue(_ lit: SATLiteral) -> Int8 {
        Self.litValue(lit, in: values)
    }

    @discardableResult
    @inline(__always)
    mutating func enqueue(_ lit: SATLiteral, fromClause: Int) -> Bool {
        let v = lit.variable
        let cur = values[v]
        if cur != 0 {
            return (lit.isNegated ? -cur : cur) == 1
        }
        values[v] = lit.isNegated ? -1 : 1
        savedPhase[v] = !lit.isNegated
        level[v] = trailLim.count
        reason[v] = fromClause
        trail.append(lit)
        return true
    }

    mutating func attachClause(_ lits: [SATLiteral], isLearnt: Bool, lbd: UInt16 = 0) -> Int {
        let cid = clauseStart.count
        clauseStart.append(clauseLits.count)
        clauseLen.append(Int32(lits.count))
        clauseLearnt.append(isLearnt)
        clauseLBD.append(lbd)
        if isLearnt { learntCount += 1 }
        clauseLits.append(contentsOf: lits)
        let isBin = lits.count == 2
        watches[lits[0].negated.index].append(Watch(clauseIndex: cid, blocker: lits[1], isBinary: isBin))
        watches[lits[1].negated.index].append(Watch(clauseIndex: cid, blocker: lits[0], isBinary: isBin))
        return cid
    }
}
