extension CDCLSolver {
    /// Unit propagation (BCP) using 2-watched literals with blocking-literal fast path.
    /// Returns the index of a falsified clause on conflict, or `-1` if propagation completes cleanly.
    mutating func propagate() -> Int {
        while propHead < trail.count {
            let p = trail[propHead]
            propHead += 1
            let falseLit = p.negated
            var ws = watches[p.index]
            watches[p.index] = []

            var i = 0
            var j = 0
            var conflict = -1
            let count = ws.count

            while i < count {
                let w = ws[i]
                i += 1
                if literalValue(w.blocker) == 1 {
                    ws[j] = w
                    j += 1
                    continue
                }
                let cid = w.clauseIndex
                // Ensure the falsified literal sits at index 1.
                if clauses[cid].lits[0] == falseLit {
                    clauses[cid].lits.swapAt(0, 1)
                }
                let first = clauses[cid].lits[0]
                if first != w.blocker && literalValue(first) == 1 {
                    ws[j] = Watch(clauseIndex: cid, blocker: first)
                    j += 1
                    continue
                }
                // Search for a non-falsified replacement watch in lits[2...].
                var foundReplacement = false
                let cLen = clauses[cid].lits.count
                var k = 2
                while k < cLen {
                    let cand = clauses[cid].lits[k]
                    if literalValue(cand) != -1 {
                        clauses[cid].lits.swapAt(1, k)
                        watches[cand.negated.index].append(Watch(clauseIndex: cid, blocker: first))
                        foundReplacement = true
                        break
                    }
                    k += 1
                }
                if foundReplacement { continue }

                ws[j] = Watch(clauseIndex: cid, blocker: first)
                j += 1
                if literalValue(first) == -1 {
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
            ws.removeLast(count - j)
            if watches[p.index].isEmpty {
                watches[p.index] = ws
            } else {
                watches[p.index].append(contentsOf: ws)
            }
            if conflict != -1 {
                propHead = trail.count
                return conflict
            }
        }
        return -1
    }

    /// 1-UIP conflict analysis returning the asserting learned clause (asserting literal at index 0,
    /// second-highest-level literal at index 1) and the non-chronological backtrack level.
    mutating func analyzeConflict(_ initialConflict: Int) -> (clause: [SATLiteral], backtrackLevel: Int) {
        nextSeenEpoch()
        let curLevel = decisionLevel
        var learnt: [SATLiteral] = [SATLiteral(raw: 0)]
        var pathCount = 0
        var p: SATLiteral?
        var cid = initialConflict
        var trailIdx = trail.count - 1

        while true {
            let startIdx = (p == nil) ? 0 : 1
            let lits = clauses[cid].lits
            for i in startIdx ..< lits.count {
                let q = lits[i]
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

        // Put the highest-decision-level non-asserting literal at index 1 for 2WL invariant.
        var btLevel = 0
        if learnt.count > 1 {
            var bestIdx = 1
            btLevel = level[learnt[1].variable]
            for i in 2 ..< learnt.count {
                let lv = level[learnt[i].variable]
                if lv > btLevel {
                    btLevel = lv
                    bestIdx = i
                }
            }
            learnt.swapAt(1, bestIdx)
        }
        return (learnt, btLevel)
    }

    private mutating func nextSeenEpoch() {
        seenEpoch &+= 1
        if seenEpoch == 0 {
            seenEpoch = 1
            for i in 0 ..< seen.count { seen[i] = 0 }
        }
    }
}
