extension CDCLSolver {
    /// Unit propagation (BCP) using 2-watched literals with zero-arena binary watch fast path
    /// and zero-ARC watch-list swapping. Returns the falsified clause index on conflict, or `-1`.
    // swiftlint:disable:next cyclomatic_complexity function_body_length
    mutating func propagate(ignoringClause ignoredCID: Int = -1) -> Int {
        var ws: [Watch] = []
        while propHead < trail.count {
            let p = trail[propHead]
            propHead += 1
            let pIdx = p.index
            let falseLit = p.negated
            ws.removeAll(keepingCapacity: true)
            swap(&ws, &watches[pIdx])

            var i = 0
            var j = 0
            var conflict = -1
            let count = ws.count

            while i < count {
                let w = ws[i]
                i += 1
                let cid = w.clauseIndex
                if cid == ignoredCID {
                    ws[j] = w
                    j += 1
                    continue
                }
                let bv = Self.litValue(w.blocker, in: values)
                if bv == 1 {
                    ws[j] = w
                    j += 1
                    continue
                }
                // Binary clause fast path: blocker IS the other literal (zero clause-arena access!).
                if w.isBinary {
                    ws[j] = w
                    j += 1
                    guard bv == -1 else {
                        _ = enqueue(w.blocker, fromClause: cid)
                        continue
                    }
                    conflict = cid
                    while i < count {
                        ws[j] = ws[i]
                        j += 1
                        i += 1
                    }
                    break
                }

                let start = clauseStart[cid]
                let cLen = Int(clauseLen[cid])
                if clauseLits[start] == falseLit {
                    clauseLits.swapAt(start, start + 1)
                }
                let first = clauseLits[start]
                if first != w.blocker && Self.litValue(first, in: values) == 1 {
                    ws[j] = Watch(clauseIndex: cid, blocker: first, isBinary: false)
                    j += 1
                    continue
                }
                var foundReplacement = false
                var k = 2
                while k < cLen {
                    let cand = clauseLits[start + k]
                    if Self.litValue(cand, in: values) != -1 {
                        clauseLits.swapAt(start + 1, start + k)
                        watches[cand.negated.index]
                            .append(
                                Watch(clauseIndex: cid, blocker: first, isBinary: false)
                            )
                        foundReplacement = true
                        break
                    }
                    k += 1
                }
                if foundReplacement { continue }

                ws[j] = Watch(clauseIndex: cid, blocker: first, isBinary: false)
                j += 1
                if Self.litValue(first, in: values) == -1 {
                    conflict = cid
                    while i < count {
                        ws[j] = ws[i]
                        j += 1
                        i += 1
                    }
                    break
                } else {
                    _ = enqueue(first, fromClause: cid)
                }
            }
            while ws.count > j { ws.removeLast() }
            if watches[pIdx].isEmpty {
                swap(&ws, &watches[pIdx])
            } else {
                watches[pIdx].append(contentsOf: ws)
            }
            if conflict != -1 {
                propHead = trail.count
                return conflict
            }
        }
        return -1
    }

    /// 1-UIP conflict analysis with local learned-clause minimization returning the asserting learned
    /// clause (asserting literal at index 0, second-highest-level literal at index 1) and backtrack level.
    mutating func analyzeConflict(_ initialConflict: Int) -> (clause: [SATLiteral], backtrackLevel: Int) {
        nextSeenEpoch()
        let curLevel = trailLim.count
        var learnt: [SATLiteral] = [SATLiteral(raw: 0)]
        var pathCount = 0
        var p: SATLiteral?
        var cid = initialConflict
        var trailIdx = trail.count - 1

        while true {
            let base = clauseStart[cid]
            let end = base + Int(clauseLen[cid])
            var idx = base
            while idx < end {
                let q = clauseLits[idx]
                idx += 1
                if let skip = p, q.variable == skip.variable { continue }
                let qv = q.variable
                if seen[qv] != seenEpoch && level[qv] > 0 {
                    seen[qv] = seenEpoch
                    heap.bump(qv)
                    if level[qv] >= curLevel {
                        pathCount += 1
                    } else {
                        learnt.append(q)
                    }
                }
            }
            while seen[trail[trailIdx].variable] != seenEpoch {
                trailIdx -= 1
            }
            let nextLit = trail[trailIdx]
            trailIdx -= 1
            p = nextLit
            seen[nextLit.variable] = 0
            pathCount -= 1
            if pathCount <= 0 {
                learnt[0] = nextLit.negated
                break
            }
            cid = reason[nextLit.variable]
        }

        // Local 1-step clause minimization: drop any non-asserting literal whose reason literals are all seen/level-0.
        if !recordProof && learnt.count > 2 {
            var writeIdx = 1
            for i in 1 ..< learnt.count {
                let lit = learnt[i]
                let r = reason[lit.variable]
                if r != -1
                    && Self.isRedundant(
                        reasonClause: r,
                        skipVar: lit.variable,
                        clauseStart: clauseStart,
                        clauseLen: clauseLen,
                        clauseLits: clauseLits,
                        level: level,
                        seen: seen,
                        seenEpoch: seenEpoch
                    )
                {
                    continue
                }
                learnt[writeIdx] = lit
                writeIdx += 1
            }
            while learnt.count > writeIdx { learnt.removeLast() }
        }

        if learnt.count == 1 {
            return (learnt, 0)
        }
        var maxIdx = 1
        var maxLevel = level[learnt[1].variable]
        for i in 2 ..< learnt.count {
            let lv = level[learnt[i].variable]
            if lv > maxLevel {
                maxLevel = lv
                maxIdx = i
            }
        }
        if maxIdx != 1 {
            learnt.swapAt(1, maxIdx)
        }
        return (learnt, Self.clampedBackjumpLevel(candidate: maxLevel, decisionLevel: curLevel))
    }

    // swiftlint:disable:next function_parameter_count
    private static func isRedundant(
        reasonClause cid: Int,
        skipVar: Int,
        clauseStart: borrowing [Int],
        clauseLen: borrowing [Int32],
        clauseLits: borrowing [SATLiteral],
        level: borrowing [Int],
        seen: borrowing [UInt32],
        seenEpoch: UInt32
    ) -> Bool {
        let base = clauseStart[cid]
        let end = base + Int(clauseLen[cid])
        var idx = base
        while idx < end {
            let v = clauseLits[idx].variable
            idx += 1
            if v == skipVar { continue }
            if level[v] > 0 && seen[v] != seenEpoch { return false }
        }
        return true
    }

    mutating func backtrack(to targetLevel: Int) {
        guard trailLim.count > targetLevel else { return }
        let stop = trailLim[targetLevel]
        for idx in stride(from: trail.count - 1, through: stop, by: -1) {
            let v = trail[idx].variable
            values[v] = 0
            reason[v] = -1
            heap.insert(v)
        }
        while trail.count > stop { trail.removeLast() }
        while trailLim.count > targetLevel { trailLim.removeLast() }
        propHead = trail.count
    }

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

    private mutating func nextSeenEpoch() {
        seenEpoch &+= 1
        if seenEpoch == 0 {
            for i in 0 ..< seen.count { seen[i] = 0 }
            seenEpoch = 1
        }
    }
}
