extension CDCLSolver {
    /// Computes the Literal Block Distance (LBD / glue score) of a clause: the number of distinct
    /// decision levels among its literals. Clauses with LBD <= 2 ("glue") are permanently retained.
    mutating func computeLBD(_ lits: [SATLiteral]) -> UInt16 {
        levelMarkEpoch &+= 1
        if levelMarkEpoch == 0 {
            for i in 0 ..< levelMark.count { levelMark[i] = 0 }
            levelMarkEpoch = 1
        }
        var count: UInt16 = 0
        for lit in lits {
            let lv = level[lit.variable]
            if lv >= levelMark.count {
                levelMark.append(contentsOf: repeatElement(0, count: lv - levelMark.count + 1))
            }
            if levelMark[lv] != levelMarkEpoch {
                levelMark[lv] = levelMarkEpoch
                if count < UInt16.max { count &+= 1 }
            }
        }
        return count
    }

    /// Reclaims high-LBD learnt clauses and compacts the flat `clauseLits` arena + `watches`,
    /// preventing BCP degradation and memory blowup on 100k–100M conflict SAT/SMT proofs.
    mutating func reduceDB() {
        let total = clauseStart.count
        var locked = [Bool](repeating: false, count: total)
        for lit in trail {
            let r = reason[lit.variable]
            if r >= 0 && r < total { locked[r] = true }
        }

        var evictable: [Int] = []
        evictable.reserveCapacity(learntCount)
        for cid in 0 ..< total where clauseLearnt[cid] && !locked[cid] {
            if clauseLen[cid] <= 2 || clauseLBD[cid] <= 2 { continue }
            evictable.append(cid)
        }
        guard evictable.count > 64 else {
            learntLimit = max(learntLimit + 1500, learntCount + 1500)
            return
        }
        evictable.sort { a, b in
            if clauseLBD[a] != clauseLBD[b] { return clauseLBD[a] > clauseLBD[b] }
            return clauseLen[a] > clauseLen[b]
        }
        let dropCount = evictable.count / 2
        var dropped = [Bool](repeating: false, count: total)
        for i in 0 ..< dropCount { dropped[evictable[i]] = true }

        compactArena(dropped: dropped, dropCount: dropCount)
    }

    private mutating func compactArena(dropped: [Bool], dropCount: Int) {
        let total = clauseStart.count
        var remap = [Int](repeating: -1, count: total)
        var newLits: [SATLiteral] = []
        newLits.reserveCapacity(clauseLits.count)
        var newStart: [Int] = []
        newStart.reserveCapacity(total - dropCount)
        var newLen: [Int32] = []
        newLen.reserveCapacity(total - dropCount)
        var newLearnt: [Bool] = []
        newLearnt.reserveCapacity(total - dropCount)
        var newLBD: [UInt16] = []
        newLBD.reserveCapacity(total - dropCount)
        var newLearntCount = 0

        let atRootLevel = trailLim.isEmpty
        for cid in 0 ..< total where !dropped[cid] {
            let s = clauseStart[cid]
            let len = Int(clauseLen[cid])
            if atRootLevel {
                var satisfied = false
                for k in s ..< (s + len) {
                    let lit = clauseLits[k]
                    if level[lit.variable] == 0 && Self.litValue(lit, in: values) == 1 {
                        satisfied = true
                        break
                    }
                }
                if satisfied { continue }
            }
            let writeStart = newLits.count
            for k in s ..< (s + len) {
                let lit = clauseLits[k]
                if atRootLevel && level[lit.variable] == 0 && Self.litValue(lit, in: values) == -1 { continue }
                newLits.append(lit)
            }
            let keptLen = newLits.count - writeStart
            guard keptLen >= 2 else { continue }
            remap[cid] = newStart.count
            newStart.append(writeStart)
            newLen.append(Int32(keptLen))
            let isL = clauseLearnt[cid]
            newLearnt.append(isL)
            if isL { newLearntCount += 1 }
            newLBD.append(clauseLBD[cid])
        }

        clauseLits = newLits
        clauseStart = newStart
        clauseLen = newLen
        clauseLearnt = newLearnt
        clauseLBD = newLBD
        learntCount = newLearntCount
        learntLimit = max(learntLimit + 1500, learntCount + 2000)

        for v in 0 ..< reason.count {
            let r = reason[v]
            if r >= 0 { reason[v] = remap[r] }
        }
        for i in 0 ..< watches.count where !watches[i].isEmpty {
            watches[i].removeAll(keepingCapacity: true)
        }
        for cid in 0 ..< clauseStart.count {
            let s = clauseStart[cid]
            let len = Int(clauseLen[cid])
            guard len >= 2 else { continue }
            let isBin = (len == 2)
            let l0 = clauseLits[s]
            let l1 = clauseLits[s + 1]
            watches[l0.negated.index].append(Watch(clauseIndex: cid, blocker: l1, isBinary: isBin))
            watches[l1.negated.index].append(Watch(clauseIndex: cid, blocker: l0, isBinary: isBin))
        }
    }
}
