internal import FormalSupport

extension SMTSolver.TheoryContext {
    /// Sound array equality with extensionality (F12):
    /// introduces a fresh boolean `eqLit` for `(= a b)` and records the pair for post-evaluation
    /// extensionality closure across ALL read/store/witness indices of `a.indexSort`.
    /// - Forward:  `eqLit => (select a i = select b i)` for every relevant index `i`.
    /// - Backward: `not eqLit => (select a w != select b w)` for a fresh Skolem witness `w`.
    mutating func arrayEq(
        _ a: SMTSolver.ArrayState,
        _ b: SMTSolver.ArrayState,
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) -> SATLiteral {
        guard a.indexSort == b.indexSort, a.elementSort == b.elementSort else {
            throw .typeError("array equality sort mismatch")
        }
        if a.nodeID == b.nodeID { return blaster.aig.trueLit }
        for entry in arrayEqualities
        where (entry.lhs.nodeID == a.nodeID && entry.rhs.nodeID == b.nodeID)
            || (entry.lhs.nodeID == b.nodeID && entry.rhs.nodeID == a.nodeID)
        {
            return entry.eqLit
        }
        let eqLit = try blaster.aig.freshLiteral(budget: &budget)
        arrayEqualities.append((lhs: a, rhs: b, eqLit: eqLit))
        return eqLit
    }

    /// Finalizes all deferred array equalities once all assertions have been evaluated, enforcing
    /// both directions of extensionality over the complete index set (all reads, store indices,
    /// and Skolem witness indices of matching sort).
    mutating func finalizeArrayEqualities(
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) {
        guard !arrayEqualities.isEmpty else { return }

        // 1. Allocate one fresh Skolem witness per distinct equality so `not eqLit` implies
        //    `select(lhs, w) != select(rhs, w)`.
        var witnessesBySort: [SMTSort.ScalarSort: [SMTSolver.ScalarValue]] = [:]
        for entry in arrayEqualities {
            do { try budget.consumeSteps(operation: "TheoryContext.extWitness") } catch { throw .limit(error) }
            let w = try freshScalar(entry.lhs.indexSort, blaster: &blaster, budget: &budget)
            witnessesBySort[entry.lhs.indexSort, default: []].append(w)
            let lv = try select(entry.lhs, at: w, blaster: &blaster, budget: &budget)
            let rv = try select(entry.rhs, at: w, blaster: &blaster, budget: &budget)
            let vEq = try scalarEq(lv, rv, blaster: &blaster, budget: &budget)
            // (not eqLit) => (lv != rv), equivalently (lv == rv) => eqLit ... no: if lv == rv at w
            // then not eqLit cannot hold, i.e., (eqLit \/ (lv != rv)), i.e., vEq => eqLit!
            blaster.aig.assertTrue(try blaster.aig.implies(vEq, entry.eqLit, budget: &budget))
        }

        // 2. Collect ALL indices of each sort: store indices, read indices, Skolem witnesses,
        //    AND min(domainSize(s), storeCount(s) + 1) distinct concrete constant indices so
        //    pigeonhole guarantees at least one untouched index for positive equalities (F12).
        var indicesBySort: [SMTSort.ScalarSort: [SMTSolver.ScalarValue]] = witnessesBySort
        var storeCountBySort: [SMTSort.ScalarSort: Int] = [:]
        for node in arrayNodes {
            if case .store(_, let idx, _) = node {
                let s = scalarSort(idx)
                indicesBySort[s, default: []].append(idx)
                storeCountBySort[s, default: 0] += 1
            }
        }
        for reads in arrayReads.values {
            for (idx, _) in reads {
                let s = scalarSort(idx)
                indicesBySort[s, default: []].append(idx)
            }
        }
        var activeSorts: [SMTSort.ScalarSort] = []
        for entry in arrayEqualities where !activeSorts.contains(entry.lhs.indexSort) {
            activeSorts.append(entry.lhs.indexSort)
        }
        for sort in activeSorts {
            try appendPigeonholeIndices(
                sort: sort,
                storeCount: storeCountBySort[sort] ?? 0,
                into: &indicesBySort,
                blaster: &blaster,
                budget: &budget
            )
        }

        // 3. Enforce forward congruence `eqLit => (select(lhs, i) == select(rhs, i))` across all
        //    deduplicated indices of matching sort.
        for entry in arrayEqualities {
            var unique: [SMTSolver.ScalarValue] = []
            for idx in indicesBySort[entry.lhs.indexSort] ?? [] where !unique.contains(idx) {
                unique.append(idx)
            }
            for idx in unique {
                do { try budget.consumeSteps(operation: "TheoryContext.extForward") } catch { throw .limit(error) }
                let lv = try select(entry.lhs, at: idx, blaster: &blaster, budget: &budget)
                let rv = try select(entry.rhs, at: idx, blaster: &blaster, budget: &budget)
                let vEq = try scalarEq(lv, rv, blaster: &blaster, budget: &budget)
                blaster.aig.assertTrue(try blaster.aig.implies(entry.eqLit, vEq, budget: &budget))
            }
        }
    }

    private func appendPigeonholeIndices(
        sort: SMTSort.ScalarSort,
        storeCount: Int,
        into indicesBySort: inout [SMTSort.ScalarSort: [SMTSolver.ScalarValue]],
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) {
        let needed = storeCount + 1
        switch sort {
            case .bool:
                indicesBySort[sort, default: []].append(.bool(blaster.aig.falseLit))
                indicesBySort[sort, default: []].append(.bool(blaster.aig.trueLit))
            case .bitVec(let w):
                let cap = w >= 30 ? needed : min(needed, 1 << w)
                for k in 0 ..< cap {
                    do { try budget.consumeSteps(operation: "TheoryContext.extPigeonhole") } catch {
                        throw .limit(error)
                    }
                    var bits = [Bool](repeating: false, count: w)
                    var v = k
                    var bitIdx = 0
                    while v > 0 && bitIdx < w {
                        bits[bitIdx] = (v & 1) != 0
                        v >>= 1
                        bitIdx += 1
                    }
                    indicesBySort[sort, default: []].append(.bv(blaster.constantBits(bits)))
                }
        }
    }

    private func scalarSort(_ val: SMTSolver.ScalarValue) -> SMTSort.ScalarSort {
        switch val {
            case .bool: return .bool
            case .bv(let bits): return .bitVec(bits.count)
        }
    }

    /// Evaluates an uninterpreted function application `(f arg0 ... argK)` via Ackermannization.
    mutating func applyUF(
        name: String,
        args: [SMTSolver.ScalarValue],
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) -> SMTSolver.ScalarValue {
        guard let decl = ufDecls[name] else { throw .unsupportedOperator("SMT operator `\(name)`") }
        guard args.count == decl.params.count else { throw .typeError("UF `\(name)` arity mismatch") }
        guard let resSort = decl.result.asScalar else {
            throw .typeError("UF `\(name)` returning Array sort is not supported")
        }
        let prevApps = ufApps[name] ?? []
        for (prevArgs, prevRes) in prevApps where prevArgs == args {
            return prevRes
        }
        let fresh = try freshScalar(resSort, blaster: &blaster, budget: &budget)
        for (prevArgs, prevRes) in prevApps {
            var argEqs: [SATLiteral] = []
            argEqs.reserveCapacity(args.count)
            var impossible = false
            for (a, b) in zip(args, prevArgs) {
                if definitelyDistinct(a, b, aig: blaster.aig) {
                    impossible = true
                    break
                }
                argEqs.append(try scalarEq(a, b, blaster: &blaster, budget: &budget))
            }
            if impossible { continue }
            let allEq = try blaster.aig.andAll(argEqs, budget: &budget)
            let resEq = try scalarEq(fresh, prevRes, blaster: &blaster, budget: &budget)
            blaster.aig.assertTrue(try blaster.aig.implies(allEq, resEq, budget: &budget))
        }
        ufApps[name, default: []].append((args, fresh))
        return fresh
    }
}
