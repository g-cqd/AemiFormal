extension CDCLSolver {
    /// Root-level clause vivification: probes short learnt clauses by tentatively assuming
    /// negations of prefix literals; if BCP derives a conflict or implies a later literal,
    /// the clause is strictly strengthened in place (called at decision level 0 on restarts).
    mutating func vivifyLearntClauses(maxClauses: Int = 64) {
        guard !recordProof, decisionLevel == 0, ok else { return }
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
                let v = literalValue(lit)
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
