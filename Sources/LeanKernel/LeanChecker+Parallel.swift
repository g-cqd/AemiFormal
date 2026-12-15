public import FormalSupport

extension LeanChecker {
    /// Builds the declaration-order index map for F04 admission-order enforcement.
    static func buildOrderMap(order: [String]) -> [String: Int] {
        var map: [String: Int] = [:]
        map.reserveCapacity(order.count)
        for (i, n) in order.enumerated() { map[n] = i }
        return map
    }

    /// Computes same-block mutual visibility (only inductive types & their constructors/recursors
    /// may refer to each other within the same inductive declaration block).
    func sameBlockVisibility(for decl: LeanDeclaration) -> Set<String> {
        let rootInd: String
        var set: Set<String> = []
        switch decl {
            case .inductive(let info):
                rootInd = info.name
            case .constructor(let info):
                rootInd = info.inductiveName
                set.insert(info.name)
            case .recursor(let info):
                rootInd = info.inductiveName
                set.insert(info.name)
            default:
                return []
        }
        let siblings = env.mutualInductives[rootInd] ?? [rootInd]
        for sib in siblings {
            set.insert(sib)
            if case .inductive(let indInfo) = env.declarations[sib] {
                set.formUnion(indInfo.constructors)
            }
        }
        return set
    }

    /// Verifies a slice of declarations from `env.declarationOrder` (used by both serial and parallel paths).
    // swiftlint:disable:next cyclomatic_complexity function_body_length
    mutating func checkRange(
        _ range: Range<Int>,
        allowedAxioms: Set<String>,
        collectAxiomReport: Bool = true
    ) throws(LeanError) -> [String: [String]] {
        let effectiveAllowed = allowedAxioms.subtracting(["sorryAx"])
        let hasAnyAxioms = env.axiomCount > 0
        let orderMap = Self.buildOrderMap(order: env.declarationOrder)
        var axiomsMap: [String: [String]] = [:]
        if collectAxiomReport { axiomsMap.reserveCapacity(range.count) }
        var axiomScratch = LeanEnvironment.AxiomScratch()
        var verifiedSortTypes: [Int: Int] = [:]
        let baseExprCount = env.exprs.count
        let baseLevelCount = env.levels.count

        for idx in range {
            let name = env.declarationOrder[idx]
            if env.unsafeDeclarations.contains(name) { continue }
            guard let decl = env.declarations[name] else {
                throw .unknownConstant(name)
            }
            currentDeclName = name
            let checkpoint = env.scratchCheckpoint()
            try validateDeclaredLevelParams(decl)
            let declType = decl.type
            let allowBlock = sameBlockVisibility(for: decl)
            let allowedLevels = Set(decl.levelParams)
            try checkVisibilityAndSafety(
                rootExprID: declType,
                declName: name,
                declIndex: idx,
                orderMap: orderMap,
                allowedLevelParams: allowedLevels,
                allowSameBlock: allowBlock
            )
            let typeSortLvl: Int
            if let cachedLvl = verifiedSortTypes[declType] {
                typeSortLvl = cachedLvl
            } else {
                let typeOfType = try inferType(declType)
                let whnfSort = try whnf(typeOfType)
                guard case .sort(let lvl) = try env.expr(whnfSort) else {
                    throw .expectedSort("declaration `\(name)` type is not a Sort")
                }
                typeSortLvl = lvl
                // Only cache base-level indices (< baseLevelCount) so scratch levels reclaimed by
                // `restoreScratch(checkpoint)` are never reused across declarations!
                if declType < baseExprCount, lvl < baseLevelCount,
                    (env.meta(declType) & (LeanEnvironment.looseBVarMask | LeanEnvironment.hasFVarBit)) == 0
                {
                    verifiedSortTypes[declType] = lvl
                }
            }
            if case .theorem = decl {
                guard try env.isLevelEquiv(typeSortLvl, 0, budget: &budget) else {
                    throw .typeMismatch(declaration: name, detail: "theorem `\(name)` type must live in Prop (Sort 0)")
                }
            }
            switch decl {
                case .axiom(let axName, let axParams, let axType):
                    try validateStandardAxiom(name: axName, levelParams: axParams, type: axType)
                case .quotient(let qName, let qParams, let qType):
                    try validateQuotient(name: qName, levelParams: qParams, type: qType)
                case .inductive(let indInfo):
                    try validateInductive(indInfo)
                case .constructor(let ctorInfo):
                    try validateConstructorAdmission(ctorInfo, declIndex: idx, orderMap: orderMap)
                case .recursor(let recInfo):
                    try checkRecursorRulesVisibility(
                        recInfo,
                        declName: name,
                        declIndex: idx,
                        orderMap: orderMap,
                        allowedLevels: allowedLevels,
                        allowBlock: allowBlock
                    )
                    try validateRecursor(recInfo)
                default:
                    break
            }
            if let value = decl.value {
                try checkVisibilityAndSafety(
                    rootExprID: value,
                    declName: name,
                    declIndex: idx,
                    orderMap: orderMap,
                    allowedLevelParams: allowedLevels,
                    allowSameBlock: allowBlock
                )
                let inferred = try inferType(value)
                guard try isDefEq(inferred, declType) else {
                    throw .typeMismatch(declaration: name, detail: "inferred value type does not match declared type")
                }
                if hasAnyAxioms {
                    let used = try env.collectAxioms(
                        of: name,
                        cache: &axiomsMap,
                        scratch: &axiomScratch,
                        budget: &budget
                    )
                    for axiom in used where !effectiveAllowed.contains(axiom) {
                        throw .disallowedAxiom(declaration: name, axiom: axiom)
                    }
                } else if collectAxiomReport {
                    axiomsMap[name] = []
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
        workers: Int = 4,
        collectAxiomReport: Bool = true
    ) async throws -> Report {
        var sealedEnv = env
        sealedEnv.sealForChecking()
        let total = range.count
        if total == 0 { return Report(checkedDeclarations: 0, axiomsByDeclaration: [:]) }
        let clampedWorkers = max(1, min(workers, total))
        if clampedWorkers <= 1 {
            var checker = LeanChecker(env: sealedEnv, budget: budget)
            let axioms = try checker.checkRange(
                range,
                allowedAxioms: allowedAxioms,
                collectAxiomReport: collectAxiomReport
            )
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
                    return try localChecker.checkRange(
                        slice,
                        allowedAxioms: allowedAxioms,
                        collectAxiomReport: collectAxiomReport
                    )
                }
            }
            var allAxioms: [String: [String]] = [:]
            if collectAxiomReport { allAxioms.reserveCapacity(total) }
            for try await partial in group {
                for (k, v) in partial { allAxioms[k] = v }
            }
            return allAxioms
        }
        return Report(checkedDeclarations: total, axiomsByDeclaration: merged)
    }
}
