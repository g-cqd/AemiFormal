public import FormalSupport

/// Arena-backed Lean 4 kernel environment holding interned levels, expressions, and declarations.
///
/// All graph and term operations are strictly iterative and bounded by ``Budget`` (ADR-0003).
public struct LeanEnvironment: Sendable {
    public private(set) var levels: [LeanLevel]
    public private(set) var exprs: [LeanExpr]
    public private(set) var declarations: [String: LeanDeclaration]
    public private(set) var declarationOrder: [String]
    /// Names of `unsafe` or `partial` declarations (skipped during safe replay, forbidden from safe declarations).
    public var unsafeDeclarations: Set<String>
    private var levelIndex: [LeanLevel: Int]
    private var exprIndex: [LeanExpr: Int]
    private var scratchLevelIndex: [LeanLevel: Int]
    private var scratchExprIndex: [LeanExpr: Int]
    private var isSealed: Bool
    private var nextFVarID: Int

    public init() {
        self.levels = [.zero]
        self.exprs = []
        self.declarations = [:]
        self.declarationOrder = []
        self.unsafeDeclarations = []
        self.levelIndex = [.zero: 0]
        self.exprIndex = [:]
        self.scratchLevelIndex = [:]
        self.scratchExprIndex = [:]
        self.isSealed = false
        self.nextFVarID = 0
    }

    /// Drops parse-time hash-consing tables so workers avoid copying large parse indices while keeping
    /// per-declaration scratch hash-consing active for fast `a == b` and WHNF/infer cache hits.
    public mutating func sealForChecking() {
        isSealed = true
        exprIndex.removeAll(keepingCapacity: false)
        levelIndex.removeAll(keepingCapacity: false)
        scratchExprIndex.removeAll(keepingCapacity: false)
        scratchLevelIndex.removeAll(keepingCapacity: false)
    }

    /// Appends a pre-deduplicated level directly during export parsing without touching hash tables.
    public mutating func appendParsedLevel(_ level: LeanLevel, budget: inout Budget) throws(LeanError) -> Int {
        do {
            try budget.checkNodes(levels.count + exprs.count + 1, operation: "LeanEnvironment.appendParsedLevel")
        } catch { throw .limit(error) }
        let id = levels.count
        levels.append(level)
        return id
    }

    /// Appends a pre-deduplicated expression directly during export parsing without touching hash tables.
    public mutating func appendParsedExpr(_ expr: LeanExpr, budget: inout Budget) throws(LeanError) -> Int {
        do {
            try budget.checkNodes(levels.count + exprs.count + 1, operation: "LeanEnvironment.appendParsedExpr")
        } catch { throw .limit(error) }
        let id = exprs.count
        exprs.append(expr)
        return id
    }

    public mutating func internLevel(_ level: LeanLevel, budget: inout Budget) throws(LeanError) -> Int {
        if isSealed {
            if let existing = scratchLevelIndex[level] { return existing }
        } else if let existing = levelIndex[level] {
            return existing
        }
        do { try budget.checkNodes(levels.count + exprs.count + 1, operation: "LeanEnvironment.internLevel") } catch {
            throw .limit(error)
        }
        let id = levels.count
        levels.append(level)
        if isSealed { scratchLevelIndex[level] = id } else { levelIndex[level] = id }
        return id
    }

    public mutating func internExpr(_ expr: LeanExpr, budget: inout Budget) throws(LeanError) -> Int {
        if isSealed {
            if let existing = scratchExprIndex[expr] { return existing }
        } else if let existing = exprIndex[expr] {
            return existing
        }
        do { try budget.checkNodes(levels.count + exprs.count + 1, operation: "LeanEnvironment.internExpr") } catch {
            throw .limit(error)
        }
        let id = exprs.count
        exprs.append(expr)
        if isSealed { scratchExprIndex[expr] = id } else { exprIndex[expr] = id }
        return id
    }

    /// Snapshot of arena counts for reclaiming transient checker scratch nodes after verifying a declaration.
    public struct ScratchCheckpoint: Sendable {
        let exprCount: Int
        let levelCount: Int
    }

    public func scratchCheckpoint() -> ScratchCheckpoint {
        ScratchCheckpoint(exprCount: exprs.count, levelCount: levels.count)
    }

    /// Reclaims transient scratch expressions/levels created after `checkpoint`, keeping peak RAM flat.
    public mutating func restoreScratch(_ checkpoint: ScratchCheckpoint) {
        if exprs.count > checkpoint.exprCount {
            if isSealed {
                scratchExprIndex.removeAll(keepingCapacity: true)
            } else {
                for idx in checkpoint.exprCount ..< exprs.count {
                    exprIndex.removeValue(forKey: exprs[idx])
                }
            }
            exprs.removeSubrange(checkpoint.exprCount...)
        }
        if levels.count > checkpoint.levelCount {
            if isSealed {
                scratchLevelIndex.removeAll(keepingCapacity: true)
            } else {
                for idx in checkpoint.levelCount ..< levels.count {
                    levelIndex.removeValue(forKey: levels[idx])
                }
            }
            levels.removeSubrange(checkpoint.levelCount...)
        }
    }

    public mutating func freshFVar(name: String, type: Int, budget: inout Budget) throws(LeanError) -> Int {
        nextFVarID += 1
        let id = exprs.count
        exprs.append(.fvar(id: nextFVarID, name: name, type: type))
        return id
    }

    public mutating func add(_ declaration: LeanDeclaration, allowDuplicate: Bool = false) throws(LeanError) {
        if declarations[declaration.name] != nil {
            if allowDuplicate { return }
            throw .duplicateDeclaration(declaration.name)
        }
        declarations[declaration.name] = declaration
        declarationOrder.append(declaration.name)
    }

    public func level(_ id: Int) throws(LeanError) -> LeanLevel {
        guard id >= 0, id < levels.count else { throw .invalidIndex(kind: "level", index: id) }
        return levels[id]
    }

    public func expr(_ id: Int) throws(LeanError) -> LeanExpr {
        guard id >= 0, id < exprs.count else { throw .invalidIndex(kind: "expr", index: id) }
        return exprs[id]
    }

    /// Iteratively computes every axiom transitively referenced by `declarationName`, reusing
    /// already-computed sets from `cache` so checking a deep declaration chain is `O(N)` instead of `O(N²)`.
    public func collectAxioms(
        of declarationName: String,
        cache: inout [String: [String]],
        budget: inout Budget
    ) throws(LeanError) -> [String] {
        if let cached = cache[declarationName] { return cached }
        guard declarations[declarationName] != nil else { throw .unknownConstant(declarationName) }
        var visitedDecls: Set<String> = []
        var visitedExprs: Set<Int> = []
        var declStack = [declarationName]
        var exprStack: [Int] = []
        var axioms: Set<String> = []

        while !declStack.isEmpty || !exprStack.isEmpty {
            do { try budget.consumeSteps(operation: "LeanEnvironment.collectAxioms") } catch { throw .limit(error) }
            if let exprID = exprStack.popLast() {
                if !visitedExprs.insert(exprID).inserted { continue }
                try collectExprDeps(
                    exprID,
                    cache: cache,
                    visitedDecls: visitedDecls,
                    declStack: &declStack,
                    exprStack: &exprStack,
                    axioms: &axioms
                )
            } else if let name = declStack.popLast() {
                if let known = cache[name] {
                    axioms.formUnion(known)
                    continue
                }
                if !visitedDecls.insert(name).inserted { continue }
                guard let decl = declarations[name] else { throw .unknownConstant(name) }
                if case .axiom(let axName, _, _) = decl { axioms.insert(axName) }
                exprStack.append(decl.type)
                if let value = decl.value { exprStack.append(value) }
            }
        }
        let sorted = axioms.sorted()
        cache[declarationName] = sorted
        return sorted
    }

    private func collectExprDeps(
        _ exprID: Int,
        cache: [String: [String]],
        visitedDecls: Set<String>,
        declStack: inout [String],
        exprStack: inout [Int],
        axioms: inout Set<String>
    ) throws(LeanError) {
        switch try expr(exprID) {
            case .const(let name, _):
                if let known = cache[name] {
                    axioms.formUnion(known)
                } else if !visitedDecls.contains(name) {
                    declStack.append(name)
                }
            case .app(let fn, let arg):
                exprStack.append(fn)
                exprStack.append(arg)
            case .lam(_, let domain, let body, _), .forallE(_, let domain, let body, _):
                exprStack.append(domain)
                exprStack.append(body)
            case .letE(_, let type, let value, let body):
                exprStack.append(type)
                exprStack.append(value)
                exprStack.append(body)
            case .proj(_, _, let structExpr):
                exprStack.append(structExpr)
            case .fvar(_, _, let type):
                exprStack.append(type)
            case .bvar, .sort, .litNat, .litStr:
                break
        }
    }

    /// Iteratively computes every axiom transitively referenced by `declarationName`.
    public func collectAxioms(of declarationName: String, budget: inout Budget) throws(LeanError) -> [String] {
        var emptyCache: [String: [String]] = [:]
        return try collectAxioms(of: declarationName, cache: &emptyCache, budget: &budget)
    }
}
