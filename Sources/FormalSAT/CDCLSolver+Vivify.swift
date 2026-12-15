extension CDCLSolver {
    mutating func pickBranchVariable() -> Int? {
        while let v = heap.popMax() {
            if values[v] == 0 { return v }
        }
        return nil
    }

    static func luby(_ index: Int) -> Int {
        var i = index
        var size = 1
        while size < i + 1 { size = (size << 1) + 1 }
        while size - 1 != i {
            size >>= 1
            if i >= size { i -= size }
        }
        return (size + 1) >> 1
    }

    /// Resets to decision level 0, flushes pending root-level unit propagations before any clause
    /// database maintenance, and optionally runs `reduceDB()` / root-level vivification.
    /// Returns `false` if root-level unsatisfiability is derived.
    mutating func performRestart(restartStep: Int) -> Bool {
        backtrack(to: 0)
        if propagate() != -1 {
            ok = false
            if recordProof { rupProof.append([]) }
            return false
        }
        if !recordProof && learntCount >= learntLimit {
            reduceDB()
        } else if recordProof && learntCount >= learntLimit {
            // Even when recording a RUP proof, deleting unused high-LBD learnt clauses from the
            // solver's watch lists keeps BCP fast without invalidating RUP: `rupProof` retains every
            // learnt clause in order, so later clauses remain RUP-implied by the accumulated proof!
            reduceDB()
        }
        if !recordProof && restartStep % 4 == 0 {
            vivifyLearntClauses(maxClauses: 48)
            if !ok { return false }
        }
        return true
    }

    /// Root-level clause vivification: probes short learnt clauses by tentatively assuming
    /// negations of prefix literals; if BCP derives a conflict or implies a later literal,
    /// the clause is strictly strengthened in place (called at decision level 0 on restarts).
    mutating func vivifyLearntClauses(maxClauses: Int = 64) {
        guard !recordProof, trailLim.isEmpty, ok else { return }
        if propagate() != -1 {
            ok = false
            return
        }
        var probed = 0
        let total = clauseStart.count
        for cid in stride(from: total - 1, through: 0, by: -1) {
            if probed >= maxClauses { break }
            guard clauseLearnt[cid], clauseLen[cid] >= 3, clauseLen[cid] <= 12 else { continue }
            probed += 1
            let start = clauseStart[cid]
            let len = Int(clauseLen[cid])
            var kept: [SATLiteral] = []
            kept.reserveCapacity(len)
            var subsumed = false

            for k in 0 ..< len {
                let lit = clauseLits[start + k]
                let v = Self.litValue(lit, in: values)
                if v == 1 {
                    subsumed = true
                    break
                }
                if v == -1 {
                    // Redundant literal already implied false by earlier assumptions -> drop it!
                    continue
                }
                kept.append(lit)
                trailLim.append(trail.count)
                _ = enqueue(lit.negated, fromClause: -1)
                if propagate(ignoringClause: cid) != -1 {
                    // Conflict with prefix WITHOUT using `cid` -> remaining literals in clause are truly redundant!
                    break
                }
            }
            backtrack(to: 0)
            guard !subsumed, kept.count < len else { continue }
            if kept.isEmpty {
                ok = false
                return
            }
            if kept.count == 1 {
                if !enqueue(kept[0], fromClause: -1) || propagate() != -1 {
                    ok = false
                    return
                }
            } else {
                let newLBD = min(clauseLBD[cid], UInt16(kept.count))
                _ = attachClause(kept, isLearnt: true, lbd: newLBD)
            }
        }
    }
}
