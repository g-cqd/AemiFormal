internal import FormalSupport

extension SMTSolver.TheoryContext {
    /// Evaluates `(= a b)` for two arrays via finite extensionality over all stored/read indices + witness.
    mutating func arrayEq(
        _ a: SMTSolver.ArrayState,
        _ b: SMTSolver.ArrayState,
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) -> SATLiteral {
        guard a.indexSort == b.indexSort, a.elementSort == b.elementSort else {
            throw .typeError("array sort mismatch in equality")
        }
        if a.nodeID == b.nodeID { return blaster.aig.trueLit }
        var indices: [SMTSolver.ScalarValue] = [try freshScalar(a.indexSort, blaster: &blaster, budget: &budget)]
        collectArrayIndices(root: a.nodeID, into: &indices)
        collectArrayIndices(root: b.nodeID, into: &indices)
        var eqLits: [SATLiteral] = []
        for idx in indices {
            let va = try select(a, at: idx, blaster: &blaster, budget: &budget)
            let vb = try select(b, at: idx, blaster: &blaster, budget: &budget)
            eqLits.append(try scalarEq(va, vb, blaster: &blaster, budget: &budget))
        }
        return try blaster.aig.andAll(eqLits, budget: &budget)
    }

    private func collectArrayIndices(root: Int, into indices: inout [SMTSolver.ScalarValue]) {
        var visited: Set<Int> = []
        var stack: [Int] = [root]
        while let nid = stack.popLast() {
            guard visited.insert(nid).inserted else { continue }
            switch arrayNodes[nid] {
                case .base(let baseID):
                    for r in arrayReads[baseID] ?? [] { indices.append(r.index) }
                case .const:
                    break
                case .store(let parent, let sIdx, _):
                    indices.append(sIdx)
                    stack.append(parent)
                case .ite(_, let t, let e):
                    stack.append(t)
                    stack.append(e)
            }
        }
    }

    /// Evaluates an uninterpreted function call `f(args...)` with exact functional congruence axioms.
    mutating func applyUF(
        name: String,
        args: [SMTSolver.ScalarValue],
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) -> SMTSolver.ScalarValue {
        guard let decl = ufDecls[name] else { throw .unsupportedOperator("SMT operator `\(name)`") }
        guard args.count == decl.params.count else {
            throw .typeError("UF `\(name)` arity mismatch: expected \(decl.params.count), got \(args.count)")
        }
        guard let resSort = decl.result.asScalar else {
            throw .typeError("UF `\(name)` returning Array sort is not supported")
        }
        let res = try freshScalar(resSort, blaster: &blaster, budget: &budget)
        let prevCalls = ufApps[name] ?? []
        for (prevArgs, prevRes) in prevCalls {
            var argEqs: [SATLiteral] = []
            for (x, y) in zip(args, prevArgs) {
                argEqs.append(try scalarEq(x, y, blaster: &blaster, budget: &budget))
            }
            let allEq = try blaster.aig.andAll(argEqs, budget: &budget)
            let resEq = try scalarEq(res, prevRes, blaster: &blaster, budget: &budget)
            blaster.aig.assertTrue(try blaster.aig.implies(allEq, resEq, budget: &budget))
        }
        ufApps[name, default: []].append((args, res))
        return res
    }
}
