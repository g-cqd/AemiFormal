/// Standalone, tiny, strictly iterative RUP (Reverse Unit Propagation) UNSAT proof checker
/// (Roadmap 0026). Uses a flat contiguous literal arena + binary-clause watch fast path
/// (8-byte `Watch`) so verification stays O(|clauses| + |proof|) with zero per-clause heap
/// allocations on large 64-bit arithmetic certificates, while remaining independent of ``CDCLSolver``.
///
/// ## Scope of certification (H9)
/// `RUPChecker` certifies **propositional UNSAT** of the bit-blasted Tseitin CNF clauses against
/// the CDCL search engine. The parser, sort checker, rewriter, bit-blaster, and array/UF encoders
/// remain inside the Trusted Computing Base (TCB).
public enum RUPChecker {
    private struct Watch {
        /// Encodes `(clauseIdx << 1) | (isBinary ? 1 : 0)` in 4 bytes so `Watch` is 8 bytes total.
        var taggedClause: UInt32
        var blocker: SATLiteral

        @inline(__always)
        init(clauseIdx: Int, blocker: SATLiteral, isBinary: Bool) {
            self.taggedClause = (UInt32(clauseIdx) << 1) | (isBinary ? 1 : 0)
            self.blocker = blocker
        }

        @inline(__always) var clauseIdx: Int { Int(taggedClause >> 1) }
        @inline(__always) var isBinary: Bool { (taggedClause & 1) != 0 }
    }

    private struct State {
        var clauseLits: [SATLiteral] = []
        var clauseStart: [Int] = []
        var clauseLen: [Int32] = []
        var watches: [[Watch]] = []
        var vals: [Int8] = []
        var trail: [SATLiteral] = []
        var scratch: [SATLiteral] = []
        var propHead = 0
        var rootConflict = false

        init(maxVar: Int, estClauses: Int) {
            let n = max(0, maxVar + 1)
            vals = [Int8](repeating: 0, count: n)
            watches = [[Watch]](repeating: [], count: n * 2)
            clauseStart.reserveCapacity(estClauses)
            clauseLen.reserveCapacity(estClauses)
            clauseLits.reserveCapacity(estClauses * 3)
            trail.reserveCapacity(n)
            scratch.reserveCapacity(32)
        }

        @inline(__always)
        static func litVal(_ lit: SATLiteral, in vals: borrowing [Int8]) -> Int8 {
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
            scratch.removeAll(keepingCapacity: true)
            for lit in raw {
                let v = Self.litVal(lit, in: vals)
                if v == 1 { return }
                if v == -1 { continue }
                scratch.append(lit)
            }
            if scratch.isEmpty {
                rootConflict = true
                return
            }
            if scratch.count > 1 {
                if scratch.count == 2 {
                    if scratch[0] == scratch[1] {
                        scratch.removeLast()
                    } else if scratch[0] == scratch[1].negated {
                        return
                    }
                } else {
                    scratch.sort()
                    var w = 0
                    for i in 0 ..< scratch.count {
                        if w > 0 && scratch[i] == scratch[w - 1] { continue }
                        if w > 0 && scratch[i] == scratch[w - 1].negated { return }
                        scratch[w] = scratch[i]
                        w += 1
                    }
                    while scratch.count > w { scratch.removeLast() }
                }
            }
            if scratch.count == 1 {
                if !assign(scratch[0]) || !propagate() {
                    rootConflict = true
                }
                return
            }
            let l0 = scratch[0]
            let l1 = scratch[1]
            let isBin = scratch.count == 2
            let cid = clauseStart.count
            clauseStart.append(clauseLits.count)
            clauseLen.append(Int32(scratch.count))
            clauseLits.append(contentsOf: scratch)
            watches[l0.negated.index].append(Watch(clauseIdx: cid, blocker: l1, isBinary: isBin))
            watches[l1.negated.index].append(Watch(clauseIdx: cid, blocker: l0, isBinary: isBin))
        }

        // swiftlint:disable:next cyclomatic_complexity function_body_length
        mutating func propagate() -> Bool {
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
                var conflict = false
                let count = ws.count
                while i < count {
                    let w = ws[i]
                    i += 1
                    let bv = Self.litVal(w.blocker, in: vals)
                    if bv == 1 {
                        ws[j] = w
                        j += 1
                        continue
                    }
                    if w.isBinary {
                        ws[j] = w
                        j += 1
                        if bv == -1 {
                            conflict = true
                            while i < count {
                                ws[j] = ws[i]
                                j += 1
                                i += 1
                            }
                            break
                        }
                        _ = assign(w.blocker)
                        continue
                    }
                    let cid = w.clauseIdx
                    let start = clauseStart[cid]
                    let len = Int(clauseLen[cid])
                    if clauseLits[start] == falseLit {
                        clauseLits.swapAt(start, start + 1)
                    }
                    let first = clauseLits[start]
                    if Self.litVal(first, in: vals) == 1 {
                        ws[j] = Watch(clauseIdx: cid, blocker: first, isBinary: false)
                        j += 1
                        continue
                    }
                    var replaced = false
                    var k = 2
                    while k < len {
                        let cand = clauseLits[start + k]
                        if Self.litVal(cand, in: vals) != -1 {
                            clauseLits.swapAt(start + 1, start + k)
                            watches[cand.negated.index].append(Watch(clauseIdx: cid, blocker: first, isBinary: false))
                            replaced = true
                            break
                        }
                        k += 1
                    }
                    if replaced { continue }
                    ws[j] = Watch(clauseIdx: cid, blocker: first, isBinary: false)
                    j += 1
                    if Self.litVal(first, in: vals) == -1 {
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
    /// Fails closed (`false`) on negative variable indices or clause-index overflow.
    public static func verify(originalClauses: [[SATLiteral]], proof: [[SATLiteral]]) -> Bool {
        guard let last = proof.last, last.isEmpty else { return false }
        let maxClauses = Int(UInt32.max >> 1)
        let (totalClauses, overflow) = originalClauses.count.addingReportingOverflow(proof.count)
        guard !overflow, totalClauses < maxClauses else { return false }
        var maxVar = -1
        for c in originalClauses {
            for l in c {
                guard l.variable >= 0 else { return false }
                if l.variable > maxVar { maxVar = l.variable }
            }
        }
        for c in proof {
            for l in c {
                guard l.variable >= 0 else { return false }
                if l.variable > maxVar { maxVar = l.variable }
            }
        }
        var state = State(maxVar: maxVar, estClauses: totalClauses)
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
