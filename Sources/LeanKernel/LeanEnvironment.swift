public import FormalSupport

/// Arena-backed Lean 4 kernel environment holding interned levels, expressions, and declarations.
///
/// Once sealed via ``sealForChecking()``, transient checker nodes allocate in isolated per-worker
/// scratch buffers (`scratchExprs` / `scratchLevels`), eliminating Copy-on-Write duplication of the
/// immutable base arena across parallel workers. All operations are strictly iterative (ADR-0003).
public struct LeanEnvironment: Sendable {
    /// Bit layout of `exprMeta[id]`: bits `0...15` = `looseBVarRange` (clamped at 65535),
    /// bit `16` = `hasFVar`, bit `17` = `hasLevelParam`.
    static let looseBVarMask: UInt32 = 0xFFFF
    static let hasFVarBit: UInt32 = 1 << 16
    static let hasLevelParamBit: UInt32 = 1 << 17

    public private(set) var levels: [LeanLevel]
    /// Per-level flag indicating whether a universe level contains any `.param`.
    public private(set) var levelHasParam: [Bool]
    public internal(set) var exprs: [LeanExpr]
    /// Per-expression packed metadata (`looseBVarRange | hasFVar | hasLevelParam`) for O(1) rewrite pruning.
    public internal(set) var exprMeta: [UInt32]
    public internal(set) var declarations: [String: LeanDeclaration]
    public private(set) var declarationOrder: [String]
    /// Number of `.axiom` declarations present in `declarations`.
    public private(set) var axiomCount: Int
    /// Names of `unsafe` or `partial` declarations (skipped during safe replay, forbidden from safe declarations).
    public var unsafeDeclarations: Set<String>
    /// Reducibility hint height per `.definition` (`0` = opaque, `1...` = regular(h), `Int32.max` = abbrev).
    public var definitionHeights: [String: Int32]
    /// Mutual inductive sibling names per inductive type (for cross-type strict positivity, RT-LK12 `p1`).
    public var mutualInductives: [String: Set<String>] = [:]
    /// Monotonic block ID assigned per inductive declaration group (prevents late/unlisted constructor injection).
    public var inductiveBlockID: [String: Int] = [:]
    var nextInductiveBlockID: Int = 1
    private var levelIndex: [LeanLevel: Int]
    private var exprIndex: [LeanExpr: Int]
    private var scratchLevels: [LeanLevel]
    var scratchLevelHasParam: [Bool]
    private var scratchExprs: [LeanExpr]
    var scratchExprMeta: [UInt32]
    private var scratchLevelIndex: [LeanLevel: Int]
    private var scratchExprIndex: [LeanExpr: Int]
    /// Dense declaration table built on `sealForChecking()` so `.const` lookups skip String hashing.
    var declTable: [LeanDeclaration] = []
    var declHeightTable: [Int32] = []
    var exprDeclID: [Int32] = []
    var isSealed: Bool
    private var nextFVarID: Int

    public init() {
        self.levels = [.zero]
        self.levelHasParam = [false]
        self.exprs = []
        self.exprMeta = []
        self.declarations = [:]
        self.declarationOrder = []
        self.axiomCount = 0
        self.unsafeDeclarations = []
        self.definitionHeights = [:]
        self.levelIndex = [.zero: 0]
        self.exprIndex = [:]
        self.scratchLevels = []
        self.scratchLevelHasParam = []
        self.scratchExprs = []
        self.scratchExprMeta = []
        self.scratchLevelIndex = [:]
        self.scratchExprIndex = [:]
        self.isSealed = false
        self.nextFVarID = 0
    }

    public var totalExprCount: Int { exprs.count + scratchExprs.count }
    public var totalLevelCount: Int { levels.count + scratchLevels.count }

    /// Freezes the base arena and drops parse-time hash tables so parallel workers share `exprs` / `levels`
    /// with zero Copy-on-Write duplication while routing transient nodes into tiny per-worker scratch arrays.
    public mutating func sealForChecking() {
        isSealed = true
        exprIndex.removeAll(keepingCapacity: false)
        levelIndex.removeAll(keepingCapacity: false)
        scratchExprIndex.removeAll(keepingCapacity: false)
        scratchLevelIndex.removeAll(keepingCapacity: false)
        buildDenseDeclTables()
    }

    /// Appends a pre-deduplicated level directly into the base arena during export parsing.
    public mutating func appendParsedLevel(_ level: LeanLevel, budget: inout Budget) throws(LeanError) -> Int {
        do {
            try budget.checkNodes(totalLevelCount + totalExprCount + 1, operation: "LeanEnvironment.appendParsedLevel")
        } catch { throw .limit(error) }
        let id = levels.count
        levels.append(level)
        levelHasParam.append(computeLevelHasParam(level))
        return id
    }

    /// Appends a pre-deduplicated expression directly into the base arena during export parsing.
    public mutating func appendParsedExpr(_ expr: LeanExpr, budget: inout Budget) throws(LeanError) -> Int {
        do {
            try budget.checkNodes(totalLevelCount + totalExprCount + 1, operation: "LeanEnvironment.appendParsedExpr")
        } catch { throw .limit(error) }
        let id = exprs.count
        exprs.append(expr)
        exprMeta.append(computeExprMeta(expr))
        return id
    }

    public mutating func internLevel(_ level: LeanLevel, budget: inout Budget) throws(LeanError) -> Int {
        if isSealed {
            if let existing = scratchLevelIndex[level] { return existing }
            do {
                try budget.checkNodes(totalLevelCount + totalExprCount + 1, operation: "LeanEnvironment.internLevel")
            } catch { throw .limit(error) }
            let id = levels.count + scratchLevels.count
            scratchLevels.append(level)
            scratchLevelHasParam.append(computeLevelHasParam(level))
            scratchLevelIndex[level] = id
            return id
        }
        if let existing = levelIndex[level] { return existing }
        do {
            try budget.checkNodes(totalLevelCount + totalExprCount + 1, operation: "LeanEnvironment.internLevel")
        } catch { throw .limit(error) }
        let id = levels.count
        levels.append(level)
        levelHasParam.append(computeLevelHasParam(level))
        levelIndex[level] = id
        return id
    }

    public mutating func internExpr(_ expr: LeanExpr, budget: inout Budget) throws(LeanError) -> Int {
        if isSealed {
            if let existing = scratchExprIndex[expr] { return existing }
            do {
                try budget.checkNodes(totalLevelCount + totalExprCount + 1, operation: "LeanEnvironment.internExpr")
            } catch { throw .limit(error) }
            let id = exprs.count + scratchExprs.count
            scratchExprs.append(expr)
            scratchExprMeta.append(computeExprMeta(expr))
            scratchExprIndex[expr] = id
            return id
        }
        if let existing = exprIndex[expr] { return existing }
        do {
            try budget.checkNodes(totalLevelCount + totalExprCount + 1, operation: "LeanEnvironment.internExpr")
        } catch { throw .limit(error) }
        let id = exprs.count
        exprs.append(expr)
        exprMeta.append(computeExprMeta(expr))
        exprIndex[expr] = id
        return id
    }

    /// Snapshot of arena counts for reclaiming transient checker scratch nodes after verifying a declaration.
    public struct ScratchCheckpoint: Sendable {
        let exprCount: Int
        let levelCount: Int
        let scratchExprCount: Int
        let scratchLevelCount: Int
    }

    public func scratchCheckpoint() -> ScratchCheckpoint {
        ScratchCheckpoint(
            exprCount: exprs.count,
            levelCount: levels.count,
            scratchExprCount: scratchExprs.count,
            scratchLevelCount: scratchLevels.count
        )
    }

    /// Reclaims transient scratch expressions/levels created after `checkpoint`, keeping peak RAM flat.
    public mutating func restoreScratch(_ checkpoint: ScratchCheckpoint) {
        if isSealed {
            if scratchExprs.count > checkpoint.scratchExprCount {
                if !scratchExprIndex.isEmpty { scratchExprIndex.removeAll(keepingCapacity: true) }
                if checkpoint.scratchExprCount == 0 {
                    scratchExprs.removeAll(keepingCapacity: true)
                    scratchExprMeta.removeAll(keepingCapacity: true)
                } else {
                    scratchExprs.removeSubrange(checkpoint.scratchExprCount...)
                    scratchExprMeta.removeSubrange(checkpoint.scratchExprCount...)
                }
            }
            if scratchLevels.count > checkpoint.scratchLevelCount {
                if !scratchLevelIndex.isEmpty { scratchLevelIndex.removeAll(keepingCapacity: true) }
                if checkpoint.scratchLevelCount == 0 {
                    scratchLevels.removeAll(keepingCapacity: true)
                    scratchLevelHasParam.removeAll(keepingCapacity: true)
                } else {
                    scratchLevels.removeSubrange(checkpoint.scratchLevelCount...)
                    scratchLevelHasParam.removeSubrange(checkpoint.scratchLevelCount...)
                }
            }
            return
        }
        if exprs.count > checkpoint.exprCount {
            for idx in checkpoint.exprCount ..< exprs.count { exprIndex.removeValue(forKey: exprs[idx]) }
            exprs.removeSubrange(checkpoint.exprCount...)
            exprMeta.removeSubrange(checkpoint.exprCount...)
        }
        if levels.count > checkpoint.levelCount {
            for idx in checkpoint.levelCount ..< levels.count { levelIndex.removeValue(forKey: levels[idx]) }
            levels.removeSubrange(checkpoint.levelCount...)
            levelHasParam.removeSubrange(checkpoint.levelCount...)
        }
    }

    public mutating func freshFVar(name: String, type: Int, budget: inout Budget) throws(LeanError) -> Int {
        nextFVarID += 1
        let fvarExpr: LeanExpr = .fvar(id: nextFVarID, name: name, type: type)
        let fvarMeta = Self.hasFVarBit | (meta(type) & Self.hasLevelParamBit)
        if isSealed {
            let id = exprs.count + scratchExprs.count
            scratchExprs.append(fvarExpr)
            scratchExprMeta.append(fvarMeta)
            return id
        }
        let id = exprs.count
        exprs.append(fvarExpr)
        exprMeta.append(fvarMeta)
        return id
    }

    public mutating func add(_ declaration: LeanDeclaration, allowDuplicate: Bool = false) throws(LeanError) {
        let key = declaration.name
        if let existing = declarations.updateValue(declaration, forKey: key) {
            declarations[key] = existing
            if allowDuplicate { return }
            throw .duplicateDeclaration(key)
        }
        if case .axiom = declaration { axiomCount += 1 }
        declarationOrder.append(key)
    }

    public func level(_ id: Int) throws(LeanError) -> LeanLevel {
        if id >= 0 && id < levels.count { return levels[id] }
        let sIdx = id - levels.count
        if sIdx >= 0 && sIdx < scratchLevels.count { return scratchLevels[sIdx] }
        throw .invalidIndex(kind: "level", index: id)
    }

    public func expr(_ id: Int) throws(LeanError) -> LeanExpr {
        if id >= 0 && id < exprs.count { return exprs[id] }
        let sIdx = id - exprs.count
        if sIdx >= 0 && sIdx < scratchExprs.count { return scratchExprs[sIdx] }
        throw .invalidIndex(kind: "expr", index: id)
    }
}
