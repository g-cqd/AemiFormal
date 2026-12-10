public import FormalSupport

extension LeanChecker {
    /// Verifies a slice of declarations from `env.declarationOrder` (used by both serial and parallel paths).
    mutating func checkRange(
        _ range: Range<Int>,
        allowedAxioms: Set<String>
    ) throws(LeanError) -> [String: [String]] {
        let effectiveAllowed = allowedAxioms.subtracting(["sorryAx"])
        var axiomsMap: [String: [String]] = [:]
        axiomsMap.reserveCapacity(range.count)

        for idx in range {
            let name = env.declarationOrder[idx]
            if env.unsafeDeclarations.contains(name) { continue }
            guard let decl = env.declarations[name] else {
                throw .unknownConstant(name)
            }
            currentDeclName = name
            let checkpoint = env.scratchCheckpoint()
            let typeOfType = try inferType(decl.type)
            let whnfSort = try whnf(typeOfType)
            guard case .sort = try env.expr(whnfSort) else {
                throw .expectedSort("declaration `\(name)` type is not a Sort")
            }
            if case .inductive(let indInfo) = decl {
                try validateInductive(indInfo)
            } else if case .recursor(let recInfo) = decl {
                try validateRecursor(recInfo)
            }
            if let value = decl.value {
                let inferred = try inferType(value)
                guard try isDefEq(inferred, decl.type) else {
                    throw .typeMismatch(declaration: name, detail: "inferred value type does not match declared type")
                }
                let used = try env.collectAxioms(of: name, budget: &budget)
                axiomsMap[name] = used
                for axiom in used where !effectiveAllowed.contains(axiom) {
                    throw .disallowedAxiom(declaration: name, axiom: axiom)
                }
            }
            clearCaches()
            env.restoreScratch(checkpoint)
        }
        return axiomsMap
    }

    /// Computes the ceiling chunk size for parallel declaration checking without overflow or division-by-zero.
    ///
    /// @fc:proof realizes smt2:partitionChunkSize
    /// @fc:spec requires: total >= 1
    /// @fc:spec requires: workers >= 1
    /// @fc:spec requires: workers <= total
    /// @fc:spec requires: total <= 1_000_000_000
    /// @fc:spec ensures: result >= 1
    /// @fc:spec ensures: result <= total
    static func partitionChunkSize(total: Int, workers: Int) -> Int {
        (total + workers - 1) / workers
    }

    /// Computes the clamped end index of a parallel worker slice `[start, end)` within `0 ..< total`.
    ///
    /// @fc:proof realizes smt2:workerSliceEnd
    /// @fc:spec requires: start >= 0
    /// @fc:spec requires: chunk >= 1
    /// @fc:spec requires: total >= 0
    /// @fc:spec requires: start <= total
    /// @fc:spec requires: chunk <= total
    /// @fc:spec requires: total <= 1_000_000_000
    /// @fc:spec ensures: result >= start
    /// @fc:spec ensures: result <= total
    static func workerSliceEnd(start: Int, chunk: Int, total: Int) -> Int {
        let raw = start + chunk
        return raw < total ? raw : total
    }

    /// Checks all declarations across `workers` structured-concurrency tasks (comparable to `nanoda_lib`'s `num_threads`).
    ///
    /// Each worker owns an isolated `LeanChecker` value sharing the immutable parsed `env` via copy-on-write
    /// and reclaiming per-declaration scratch nodes, avoiding lock contention across P-cores.
    public static func checkAllParallel(
        env: LeanEnvironment,
        budget: Budget = Budget(),
        allowedAxioms: Set<String> = standardAxioms,
        workers: Int = 4
    ) async throws -> Report {
        let total = env.declarationOrder.count
        let clampedWorkers = max(1, min(workers, total))
        if clampedWorkers <= 1 {
            var checker = LeanChecker(env: env, budget: budget)
            return try checker.checkAll(allowedAxioms: allowedAxioms)
        }
        let chunkSize = partitionChunkSize(total: total, workers: clampedWorkers)
        let merged = try await withThrowingTaskGroup(of: [String: [String]].self) { group in
            for w in 0 ..< clampedWorkers {
                let start = w * chunkSize
                let end = workerSliceEnd(start: start, chunk: chunkSize, total: total)
                guard start < end else { continue }
                group.addTask {
                    var localChecker = LeanChecker(env: env, budget: budget)
                    return try localChecker.checkRange(start ..< end, allowedAxioms: allowedAxioms)
                }
            }
            var allAxioms: [String: [String]] = [:]
            allAxioms.reserveCapacity(total)
            for try await partial in group {
                for (k, v) in partial { allAxioms[k] = v }
            }
            return allAxioms
        }
        return Report(checkedDeclarations: total, axiomsByDeclaration: merged)
    }
}
