internal import FormalKernels
public import FormalSupport

extension LeanChecker {
    /// Result returned by streaming incremental verification of a classic `lean4export` file.
    public struct StreamReport: Equatable, Sendable {
        public let checkedDeclarations: Int
        public let peakExprNodes: Int
        public let retainedExprNodes: Int
        public let reclaimedProofExprs: Int
    }

    private struct StreamState {
        var parseState = LeanExportParser.ParseState()
        var tokens: [LeanExportParser.TokenSlice] = []
        var checker: LeanChecker
        let effectiveAllowed: Set<LeanExactName>
        let reclaimTheoremProofs: Bool
        var verifiedSortTypes: [Int: Int] = [:]
        var checkedDecls = 0
        var peakExprs = 0
        var reclaimedExprs = 0

        init(allowedAxioms: Set<String>, reclaimTheoremProofs: Bool, budget: Budget) {
            self.checker = LeanChecker(env: LeanEnvironment(), budget: budget)
            self.effectiveAllowed = Set(allowedAxioms.map(LeanExactName.init)).subtracting([LeanExactName("sorryAx")])
            self.reclaimTheoremProofs = reclaimTheoremProofs
            self.parseState.streamingReclaimEnabled = reclaimTheoremProofs
            self.tokens.reserveCapacity(12)
        }
    }

    /// Streams a classic `lean4export` proof file in bounded chunks, type-checking every declaration
    /// incrementally as it arrives and reclaiming dead opaque `#THM` proof-body expression nodes so
    /// 100M-line / multi-gigabyte proof files verify in bounded memory (ADR-0003: strictly iterative).
    public static func checkClassicStream(
        readChunk: () throws(LeanError) -> [UInt8],
        allowedAxioms: Set<String> = standardAxioms,
        reclaimTheoremProofs: Bool = true,
        budget: inout Budget
    ) throws(LeanError) -> StreamReport {
        var state = StreamState(
            allowedAxioms: allowedAxioms,
            reclaimTheoremProofs: reclaimTheoremProofs,
            budget: budget
        )
        var buffer: [UInt8] = []
        buffer.reserveCapacity(512 * 1024)
        var totalBytes = 0
        var lineNo = 0

        while true {
            let chunk = try readChunk()
            if chunk.isEmpty { break }
            totalBytes += chunk.count
            do { try budget.checkBytes(totalBytes, operation: "LeanChecker.checkClassicStream") } catch {
                throw .limit(error)
            }
            buffer.append(contentsOf: chunk)
            let starts = ByteScanner.lineStarts(in: buffer)
            guard starts.count > 1 else { continue }
            let completeLines = starts.count - 1
            for i in 0 ..< completeLines {
                lineNo += 1
                if (lineNo & 1023) == 0 {
                    do { try budget.consumeSteps(1024, operation: "LeanChecker.checkClassicStream") } catch {
                        throw .limit(error)
                    }
                }
                let ls = starts[i]
                let rawEnd = starts[i + 1] - 1
                let le = (rawEnd > ls && buffer[rawEnd - 1] == 0x0D) ? (rawEnd - 1) : rawEnd
                try processStreamedLine(buffer, start: ls, end: le, lineNo: lineNo, state: &state, budget: &budget)
            }
            let tailStart = starts[completeLines]
            if tailStart >= buffer.count {
                buffer.removeAll(keepingCapacity: true)
            } else {
                let remaining = buffer.count - tailStart
                for k in 0 ..< remaining { buffer[k] = buffer[tailStart + k] }
                buffer.removeLast(tailStart)
            }
        }
        if !buffer.isEmpty {
            lineNo += 1
            let le = (buffer.last == 0x0D) ? (buffer.count - 1) : buffer.count
            try processStreamedLine(buffer, start: 0, end: le, lineNo: lineNo, state: &state, budget: &budget)
        }
        return StreamReport(
            checkedDeclarations: state.checkedDecls,
            peakExprNodes: state.peakExprs,
            retainedExprNodes: state.parseState.env.exprs.count,
            reclaimedProofExprs: state.reclaimedExprs
        )
    }

    // swiftlint:disable:next function_parameter_count
    private static func processStreamedLine(
        _ buffer: [UInt8],
        start: Int,
        end: Int,
        lineNo: Int,
        state: inout StreamState,
        budget: inout Budget
    ) throws(LeanError) {
        let prevDeclCount = state.parseState.env.declarationOrder.count
        try LeanExportParser.parseClassicLine(
            buffer,
            start: start,
            end: end,
            lineNo: lineNo,
            tokens: &state.tokens,
            state: &state.parseState,
            budget: &budget
        )
        if state.parseState.env.exprs.count > state.peakExprs {
            state.peakExprs = state.parseState.env.exprs.count
        }
        guard state.parseState.env.declarationOrder.count > prevDeclCount else { return }

        let declName = state.parseState.env.declarationOrder[prevDeclCount]
        let watermarkBeforeDecl = state.parseState.lastNonProofExprCount
        swap(&state.checker.env, &state.parseState.env)
        state.checker.budget = budget
        state.checker.env.isSealed = true
        try state.checker.verifySingleStreamedDeclaration(
            named: declName,
            effectiveAllowed: state.effectiveAllowed,
            verifiedSortTypes: &state.verifiedSortTypes
        )
        state.checkedDecls += 1
        state.checker.env.unsealForStreaming()
        if state.reclaimTheoremProofs,
            case .theorem(_, _, let declType, _) = state.checker.env.declaration(declName)
        {
            state.checker.env.eraseVerifiedTheoremBody(named: declName)
            if declType < watermarkBeforeDecl && state.checker.env.exprs.count > watermarkBeforeDecl {
                state.reclaimedExprs += (state.checker.env.exprs.count - watermarkBeforeDecl)
                state.checker.env.truncateBaseExprs(to: watermarkBeforeDecl)
                state.parseState.reclaimProofWindow()
            } else {
                state.parseState.commitProofWindow(newWatermark: state.checker.env.exprs.count)
            }
        } else {
            state.parseState.commitProofWindow(newWatermark: state.checker.env.exprs.count)
        }
        budget = state.checker.budget
        swap(&state.checker.env, &state.parseState.env)
    }

    // swiftlint:disable:next function_body_length
    private mutating func verifySingleStreamedDeclaration(
        named name: String,
        effectiveAllowed: Set<LeanExactName>,
        verifiedSortTypes: inout [Int: Int]
    ) throws(LeanError) {
        if env.isUnsafe(name) { return }
        guard let decl = env.declaration(name) else { throw .unknownConstant(name) }
        let declIndex = env.declarationOrder.count - 1
        let orderMap = Self.buildOrderMap(order: env.declarationOrder)
        let allowBlock = sameBlockVisibility(for: decl)
        let allowedLevels = Set(decl.levelParams.map(LeanExactName.init))
        currentDeclName = name
        let checkpoint = env.scratchCheckpoint()
        try validateDeclaredLevelParams(decl)
        let declType = decl.type
        let baseExprCount = env.exprs.count
        let baseLevelCount = env.levels.count
        try checkVisibilityAndSafety(
            rootExprID: declType,
            declName: name,
            declIndex: declIndex,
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
                try validateConstructorAdmission(ctorInfo, declIndex: declIndex, orderMap: orderMap)
            case .recursor(let recInfo):
                for rhs in recInfo.exactRules.values {
                    try checkVisibilityAndSafety(
                        rootExprID: rhs,
                        declName: name,
                        declIndex: declIndex,
                        orderMap: orderMap,
                        allowedLevelParams: allowedLevels,
                        allowSameBlock: allowBlock
                    )
                }
                try validateRecursor(recInfo)
            default:
                break
        }
        if let value = decl.value, value >= 0 {
            try checkVisibilityAndSafety(
                rootExprID: value,
                declName: name,
                declIndex: declIndex,
                orderMap: orderMap,
                allowedLevelParams: allowedLevels,
                allowSameBlock: allowBlock
            )
            let inferred = try inferType(value)
            guard try isDefEq(inferred, declType) else {
                throw .typeMismatch(declaration: name, detail: "inferred value type does not match declared type")
            }
            if env.axiomCount > 0 {
                var axiomsMap: [LeanExactName: [String]] = [:]
                var axiomScratch = LeanEnvironment.AxiomScratch()
                let used = try env.collectAxioms(of: name, cache: &axiomsMap, scratch: &axiomScratch, budget: &budget)
                for axiom in used where !effectiveAllowed.contains(LeanExactName(axiom)) {
                    throw .disallowedAxiom(declaration: name, axiom: axiom)
                }
            }
        }
        if Self.isBinaryNatOp(name) {
            try registerNatOpIfCanonical(name, decl: decl)
        }
        clearCaches()
        env.restoreScratch(checkpoint)
    }
}
