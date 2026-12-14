internal import FormalSupport

extension SMTSolver {
    /// Result of extracting acyclic top-level SSA definitional equalities `(assert (= sym rhs))`
    /// so `checkStateModel` can bind `env[sym] = evalTerm(rhs)` directly without allocating
    /// redundant 64-bit SAT variables and equality clauses (while preserving exact `get-model` values!).
    struct DefinitionalPlan {
        /// Acyclic definitions in topological evaluation order (`rhs` only references earlier or free vars).
        let orderedDefs: [(name: String, rhs: Int)]
        /// Set of eliminated defined symbol names (skip fresh SAT allocation for these).
        let definedNames: Set<String>
        /// Remaining non-definitional assertions that must be asserted true in the AIG/SAT solver.
        let remainingAssertions: [Int]
    }

    static func extractDefinitionalPlan(
        terms: [SMTTerm],
        assertions: [Int],
        declared: [String: SMTSort],
        budget: inout Budget
    ) throws(SATError) -> DefinitionalPlan {
        // Flatten top-level `(and ...)` so `(not (=> A P))` -> `(and A (not P))` conjuncts are visible.
        var flat: [Int] = []
        flat.reserveCapacity(assertions.count)
        var stack = Array(assertions.reversed())
        while let id = stack.popLast() {
            do { try budget.consumeSteps(operation: "SMTSolver.substFlatten") } catch { throw .limit(error) }
            if id >= 0, id < terms.count, case .apply("and", _, let args) = terms[id] {
                for a in args.reversed() { stack.append(a) }
            } else {
                flat.append(id)
            }
        }

        // Candidate definitional equalities: `(= sym rhs)` where `sym` is a declared Bool/BitVec
        // (never Array, so TheoryContext array tracking stays untouched) and `sym ∉ FV(rhs)`.
        var candidateBySym: [String: (flatIdx: Int, rhs: Int)] = [:]
        var defCount: [String: Int] = [:]
        for (idx, aid) in flat.enumerated() {
            do { try budget.consumeSteps(operation: "SMTSolver.substScan") } catch { throw .limit(error) }
            guard let (sym, rhs) = extractTopLevelDef(aid, terms: terms, declared: declared) else { continue }
            defCount[sym, default: 0] += 1
            if defCount[sym] == 1 {
                candidateBySym[sym] = (idx, rhs)
            } else {
                candidateBySym.removeValue(forKey: sym)
            }
        }
        guard !candidateBySym.isEmpty else {
            return DefinitionalPlan(orderedDefs: [], definedNames: [], remainingAssertions: flat)
        }

        // Collect free variables of each candidate RHS (strictly iterative, ADR-0003).
        let (ordered, eliminatedIndices, definedNames) = try topoOrderDefinitions(
            candidates: candidateBySym,
            terms: terms,
            budget: &budget
        )
        var remaining: [Int] = []
        remaining.reserveCapacity(flat.count - eliminatedIndices.count)
        for (idx, aid) in flat.enumerated() where !eliminatedIndices.contains(idx) {
            remaining.append(aid)
        }
        return DefinitionalPlan(
            orderedDefs: ordered,
            definedNames: definedNames,
            remainingAssertions: remaining
        )
    }

    private static func topoOrderDefinitions(
        candidates: [String: (flatIdx: Int, rhs: Int)],
        terms: [SMTTerm],
        budget: inout Budget
    ) throws(SATError) -> (
        ordered: [(name: String, rhs: Int)], eliminatedIndices: Set<Int>, definedNames: Set<String>
    ) {
        var inDegree: [String: Int] = [:]
        var revEdges: [String: [String]] = [:]
        for (sym, entry) in candidates {
            let fv = try collectSymbols(in: entry.rhs, terms: terms, budget: &budget)
            if fv.contains(sym) { continue }
            let defDeps = fv.filter { candidates[$0] != nil }.sorted()
            inDegree[sym] = defDeps.count
            for d in defDeps { revEdges[d, default: []].append(sym) }
        }

        // Iterative Kahn topological sort: any symbol on a cycle stays out of `ordered` (100% sound!).
        var queue = inDegree.filter { $0.value == 0 }.map(\.key).sorted()
        var qHead = 0
        var ordered: [(name: String, rhs: Int)] = []
        var eliminatedIndices: Set<Int> = []
        var definedNames: Set<String> = []
        while qHead < queue.count {
            do { try budget.consumeSteps(operation: "SMTSolver.substTopo") } catch { throw .limit(error) }
            let sym = queue[qHead]
            qHead += 1
            guard let entry = candidates[sym] else { continue }
            ordered.append((sym, entry.rhs))
            eliminatedIndices.insert(entry.flatIdx)
            definedNames.insert(sym)
            for next in revEdges[sym] ?? [] {
                guard let deg = inDegree[next] else { continue }
                let nd = deg - 1
                inDegree[next] = nd
                if nd == 0 { queue.append(next) }
            }
        }
        return (ordered, eliminatedIndices, definedNames)
    }

    private static func extractTopLevelDef(
        _ id: Int,
        terms: [SMTTerm],
        declared: [String: SMTSort]
    ) -> (String, Int)? {
        guard id >= 0, id < terms.count,
            case .apply("=", _, let args) = terms[id], args.count == 2
        else { return nil }
        let a = args[0]
        let b = args[1]
        if let sym = declaredSymbol(a, terms: terms, declared: declared) {
            return (sym, b)
        }
        if let sym = declaredSymbol(b, terms: terms, declared: declared) {
            return (sym, a)
        }
        return nil
    }

    private static func declaredSymbol(
        _ id: Int,
        terms: [SMTTerm],
        declared: [String: SMTSort]
    ) -> String? {
        guard id >= 0, id < terms.count, case .symbol(let name) = terms[id],
            let sort = declared[name], sort.asScalar != nil
        else { return nil }
        return name
    }

    private static func collectSymbols(
        in rootID: Int,
        terms: [SMTTerm],
        budget: inout Budget
    ) throws(SATError) -> Set<String> {
        var found: Set<String> = []
        var visited: Set<Int> = []
        var stack: [Int] = [rootID]
        while let id = stack.popLast() {
            do { try budget.consumeSteps(operation: "SMTSolver.substCollect") } catch { throw .limit(error) }
            guard id >= 0, id < terms.count, visited.insert(id).inserted else { continue }
            switch terms[id] {
                case .symbol(let name):
                    found.insert(name)
                case .apply(_, _, let args):
                    stack.append(contentsOf: args)
                case .constArray(_, _, let valID):
                    stack.append(valID)
                case .letExpr(let bindings, let body):
                    stack.append(body)
                    for (_, rhs) in bindings { stack.append(rhs) }
                case .boolLit, .bvLit:
                    break
            }
        }
        return found
    }
}
