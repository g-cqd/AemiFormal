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
                let used = try env.collectAxioms(of: name, cache: &axiomsMap, budget: &budget)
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
    public static func checkAllParallel(
        env: LeanEnvironment,
        budget: Budget = Budget(),
        allowedAxioms: Set<String> = standardAxioms,
        workers: Int = 4
    ) async throws -> Report {
        try await checkRangeParallel(
            env: env,
            range: 0 ..< env.declarationOrder.count,
            budget: budget,
            allowedAxioms: allowedAxioms,
            workers: workers
        )
    }

    /// Checks declarations in `range` across `workers` tasks (used for `--target-only` module checking).
    public static func checkRangeParallel(
        env: LeanEnvironment,
        range: Range<Int>,
        budget: Budget = Budget(),
        allowedAxioms: Set<String> = standardAxioms,
        workers: Int = 4
    ) async throws -> Report {
        var sealedEnv = env
        sealedEnv.sealForChecking()
        let total = range.count
        if total == 0 { return Report(checkedDeclarations: 0, axiomsByDeclaration: [:]) }
        let clampedWorkers = max(1, min(workers, total))
        if clampedWorkers <= 1 {
            var checker = LeanChecker(env: sealedEnv, budget: budget)
            let axioms = try checker.checkRange(range, allowedAxioms: allowedAxioms)
            return Report(checkedDeclarations: total, axiomsByDeclaration: axioms)
        }
        let chunkSize = partitionChunkSize(total: total, workers: clampedWorkers)
        let snapshot = sealedEnv
        let baseStart = range.lowerBound
        let merged = try await withThrowingTaskGroup(of: [String: [String]].self) { group in
            for w in 0 ..< clampedWorkers {
                let relStart = w * chunkSize
                let relEnd = workerSliceEnd(start: relStart, chunk: chunkSize, total: total)
                guard relStart < relEnd else { continue }
                let slice = (baseStart + relStart) ..< (baseStart + relEnd)
                group.addTask {
                    var localChecker = LeanChecker(env: snapshot, budget: budget)
                    return try localChecker.checkRange(slice, allowedAxioms: allowedAxioms)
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
