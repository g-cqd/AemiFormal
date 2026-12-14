/// Standalone, tiny, strictly iterative RUP (Reverse Unit Propagation) UNSAT proof checker
/// (Roadmap 0026). Uses 2-watched-literal propagation so verification stays O(|clauses| + |proof|)
/// even on large 64-bit arithmetic certificates, while remaining independent of ``CDCLSolver``.
///
/// ## Scope of certification (H9)
/// `RUPChecker` certifies **propositional UNSAT** of the bit-blasted Tseitin CNF clauses against
/// the CDCL search engine. The parser, sort checker, rewriter, bit-blaster, and array/UF encoders
/// remain inside the Trusted Computing Base (TCB).
public enum RUPChecker {
    private struct Watch {
        var clauseIdx: Int
        var blocker: SATLiteral
    }

    private struct State {
        var clauses: [[SATLiteral]] = []
        var watches: [[Watch]] = []
        var vals: [Int8] = []
        var trail: [SATLiteral] = []
        var rootTrailEnd = 0
        var propHead = 0
        var rootConflict = false

        init(maxVar: Int) {
            let n = max(0, maxVar + 1)
            vals = [Int8](repeating: 0, count: n)
            watches = [[Watch]](repeating: [], count: n * 2)
        }

        @inline(__always)
        func litVal(_ lit: SATLiteral) -> Int8 {
            let v = vals[lit.variable]
            return lit.isNegated ? -v : v
        }

        @inline(__always)
        mutating func assign(_ lit: SATLiteral) -> Bool {
            let v = lit.variable
            let cur = vals[v]
            if cur != 0 { return (lit.isNegated ? -cur : cur) == 1 }
            vals[v] = lit.isNegated ? -1 : 1
            trail.append(lit)
            return true
        }

        mutating func addClause(_ raw: [SATLiteral]) {
            if rootConflict { return }
            guard let clause = normalizeClause(raw) else { return }
            if clause.isEmpty {
                rootConflict = true
                return
            }
            if clause.count == 1 {
                if !assign(clause[0]) || !propagate() {
                    rootConflict = true
                }
                rootTrailEnd = trail.count
                return
            }
            let cid = clauses.count
            clauses.append(clause)
            watches[clause[0].negated.index].append(Watch(clauseIdx: cid, blocker: clause[1]))
            watches[clause[1].negated.index].append(Watch(clauseIdx: cid, blocker: clause[0]))
        }

        private func normalizeClause(_ raw: [SATLiteral]) -> [SATLiteral]? {
            var out: [SATLiteral] = []
            out.reserveCapacity(raw.count)
            for lit in raw {
                let v = litVal(lit)
                if v == 1 { return nil }
                if v == -1 { continue }
                out.append(lit)
            }
            if out.count <= 1 { return out }
            out.sort()
            var w = 0
            for i in 0 ..< out.count {
                if w > 0 && out[i] == out[w - 1] { continue }
                if w > 0 && out[i] == out[w - 1].negated { return nil }
                out[w] = out[i]
                w += 1
            }
            while out.count > w { out.removeLast() }
            return out
        }

        mutating func propagate() -> Bool {
            while propHead < trail.count {
                let p = trail[propHead]
                propHead += 1
                let pIdx = p.index
                let falseLit = p.negated
                var ws: [Watch] = []
                swap(&ws, &watches[pIdx])
                var i = 0
                var j = 0
                var conflict = false
                let count = ws.count
                while i < count {
                    let w = ws[i]
                    i += 1
                    if litVal(w.blocker) == 1 {
                        ws[j] = w
                        j += 1
                        continue
                    }
                    let cid = w.clauseIdx
                    if clauses[cid][0] == falseLit {
                        clauses[cid].swapAt(0, 1)
                    }
                    let first = clauses[cid][0]
                    if litVal(first) == 1 {
                        ws[j] = Watch(clauseIdx: cid, blocker: first)
                        j += 1
                        continue
                    }
                    var replaced = false
                    let len = clauses[cid].count
                    var k = 2
                    while k < len {
                        let cand = clauses[cid][k]
                        if litVal(cand) != -1 {
                            clauses[cid].swapAt(1, k)
                            watches[cand.negated.index].append(Watch(clauseIdx: cid, blocker: first))
                            replaced = true
                            break
                        }
                        k += 1
                    }
                    if replaced { continue }
                    ws[j] = Watch(clauseIdx: cid, blocker: first)
                    j += 1
                    if litVal(first) == -1 {
                        conflict = true
                        while i < count {
                            ws[j] = ws[i]
                            j += 1
                            i += 1
                        }
                        break
                    }
                    _ = assign(first)
                }
                while ws.count > j { ws.removeLast() }
                if watches[pIdx].isEmpty {
                    swap(&ws, &watches[pIdx])
                } else {
                    watches[pIdx].append(contentsOf: ws)
                }
                if conflict {
                    propHead = trail.count
                    return false
                }
            }
            return true
        }

        mutating func checkRUP(_ lemma: [SATLiteral]) -> Bool {
            if rootConflict { return true }
            let saved = trail.count
            propHead = saved
            var conflict = false
            for lit in lemma where !assign(lit.negated) {
                conflict = true
                break
            }
            if !conflict {
                conflict = !propagate()
            }
            for idx in stride(from: trail.count - 1, through: saved, by: -1) {
                vals[trail[idx].variable] = 0
            }
            while trail.count > saved { trail.removeLast() }
            propHead = trail.count
            return conflict
        }
    }

    /// Returns `true` iff every clause in `proof` is implied by RUP from `originalClauses` plus
    /// previously verified proof clauses, culminating in the empty clause `[]`.
    public static func verify(originalClauses: [[SATLiteral]], proof: [[SATLiteral]]) -> Bool {
        guard let last = proof.last, last.isEmpty else { return false }
        var maxVar = -1
        for c in originalClauses {
            for l in c where l.variable > maxVar { maxVar = l.variable }
        }
        for c in proof {
            for l in c where l.variable > maxVar { maxVar = l.variable }
        }
        var state = State(maxVar: maxVar)
        for clause in originalClauses {
            state.addClause(clause)
        }
        for lemma in proof {
            if !state.checkRUP(lemma) { return false }
            if lemma.isEmpty { return true }
            state.addClause(lemma)
        }
        return false
    }
}
