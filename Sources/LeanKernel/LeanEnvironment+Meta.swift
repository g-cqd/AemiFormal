internal import FormalSupport

extension LeanEnvironment {
    /// Byte-exact UTF-8 declaration lookup (never conflates NFC vs NFD Lean names, Report #21 §1).
    public func declaration(_ name: String) -> LeanDeclaration? { exactDeclarations[LeanExactName(name)] }

    mutating func markUnsafe(_ name: String) {
        unsafeDeclarations.insert(name)
        exactUnsafeDeclarations.insert(LeanExactName(name))
    }

    func isUnsafe(_ name: String) -> Bool {
        exactUnsafeDeclarations.contains(LeanExactName(name))
            || unsafeDeclarations.contains(where: { leanExactStringEquals($0, name) })
    }

    mutating func registerInductiveBlock(name: String, blockID: Int, mutuals: Set<String>? = nil) {
        let exact = LeanExactName(name)
        inductiveBlockID[name] = blockID
        exactInductiveBlockID[exact] = blockID
        if let mutuals {
            mutualInductives[name] = mutuals
            exactMutualInductives[exact] = Set(mutuals.map(LeanExactName.init))
        }
    }

    func blockID(of name: String) -> Int? { exactInductiveBlockID[LeanExactName(name)] }

    func mutualSiblings(of name: String) -> [String] {
        if let exact = exactMutualInductives[LeanExactName(name)] { return exact.map(\.raw) }
        return [name]
    }

    /// Byte-exact rule lookup for `RecursorInfo.rules` (prevents NFC/NFD constructor rule aliasing).
    static func exactRule(in rec: LeanDeclaration.RecursorInfo, for ctorName: String) -> Int? {
        for (k, v) in rec.rules where leanExactStringEquals(k, ctorName) { return v }
        return nil
    }

    public mutating func add(_ declaration: LeanDeclaration, allowDuplicate: Bool = false) throws(LeanError) {
        let key = declaration.name
        let exactKey = LeanExactName(key)
        if let existing = exactDeclarations.updateValue(declaration, forKey: exactKey) {
            exactDeclarations[exactKey] = existing
            if allowDuplicate { return }
            throw .duplicateDeclaration(key)
        }
        declarations[key] = declaration
        if case .axiom = declaration { axiomCount += 1 }
        declarationOrder.append(key)
    }

    /// Reclaims transient proof-body expressions above `watermark` after verifying an opaque `#THM`.
    mutating func truncateBaseExprs(to watermark: Int) {
        guard watermark >= 0, watermark < exprs.count else { return }
        exprs.removeSubrange(watermark...)
        exprMeta.removeSubrange(watermark...)
    }

    /// Replaces a verified `#THM`'s stored proof-body index with a sentinel after verification.
    mutating func eraseVerifiedTheoremBody(named name: String) {
        let exact = LeanExactName(name)
        guard case .theorem(let n, let params, let type, _) = exactDeclarations[exact] else { return }
        let erased: LeanDeclaration = .theorem(name: n, levelParams: params, type: type, value: -1)
        exactDeclarations[exact] = erased
        declarations[name] = erased
    }

    /// Temporarily unseals the base arena for appending the next streamed declaration batch.
    mutating func unsealForStreaming() {
        isSealed = false
    }

    /// Populates dense `Int32`-indexed `declTable`, `declHeightTable`, and `exprDeclID` once per sealed
    /// environment so CIC hot loops (`inferType`, `whnf`, `deltaHeadInfo`) avoid String hashing.
    mutating func buildDenseDeclTables() {
        guard declTable.count != declarationOrder.count || exprDeclID.count != exprs.count else { return }
        var nameToID: [LeanExactName: Int32] = [:]
        nameToID.reserveCapacity(declarationOrder.count)
        declTable.removeAll(keepingCapacity: true)
        declTable.reserveCapacity(declarationOrder.count)
        declHeightTable.removeAll(keepingCapacity: true)
        declHeightTable.reserveCapacity(declarationOrder.count)
        for name in declarationOrder {
            let exact = LeanExactName(name)
            guard let decl = exactDeclarations[exact] else { continue }
            let id = Int32(declTable.count)
            nameToID[exact] = id
            declTable.append(decl)
            declHeightTable.append(definitionHeights[name] ?? 1)
        }
        exprDeclID = [Int32](repeating: -1, count: exprs.count)
        for i in 0 ..< exprs.count {
            if case .const(let name, _) = exprs[i], let did = nameToID[LeanExactName(name)] {
                exprDeclID[i] = did
            }
        }
    }

    /// O(1) zero-String-hash declaration lookup for base `.const` expressions (falls back to byte-exact dict for scratch).
    @inline(__always)
    func fastDecl(forExpr id: Int, name: String) -> LeanDeclaration? {
        if id >= 0 && id < exprDeclID.count {
            let did = exprDeclID[id]
            if did >= 0 { return declTable[Int(did)] }
        }
        return exactDeclarations[LeanExactName(name)]
    }

    /// O(1) zero-String-hash declaration + reducibility height lookup for base `.const` expressions.
    @inline(__always)
    func fastDeclAndHeight(forExpr id: Int, name: String) -> (LeanDeclaration, Int32)? {
        if id >= 0 && id < exprDeclID.count {
            let did = exprDeclID[id]
            if did >= 0 {
                let idx = Int(did)
                return (declTable[idx], declHeightTable[idx])
            }
        }
        guard let decl = exactDeclarations[LeanExactName(name)] else { return nil }
        return (decl, definitionHeights[name] ?? 1)
    }
    @inline(__always)
    func hasLevelParam(_ id: Int) -> Bool {
        if id >= 0 && id < levelHasParam.count { return levelHasParam[id] }
        let sIdx = id - levelHasParam.count
        if sIdx >= 0 && sIdx < scratchLevelHasParam.count { return scratchLevelHasParam[sIdx] }
        return true
    }

    @inline(__always)
    func meta(_ id: Int) -> UInt32 {
        if id >= 0 && id < exprMeta.count { return exprMeta[id] }
        let sIdx = id - exprMeta.count
        if sIdx >= 0 && sIdx < scratchExprMeta.count { return scratchExprMeta[sIdx] }
        return Self.looseBVarMask | Self.hasFVarBit | Self.hasLevelParamBit
    }

    func computeLevelHasParam(_ level: LeanLevel) -> Bool {
        switch level {
            case .zero: return false
            case .param: return true
            case .succ(let inner): return hasLevelParam(inner)
            case .max(let a, let b), .imax(let a, let b): return hasLevelParam(a) || hasLevelParam(b)
        }
    }

    /// Shifts a binder body's saturated 16-bit `looseBVarRange` down by 1 when closing a binder.
    ///
    /// @fc:proof realizes smt2:shiftLooseBVarRange
    /// @fc:spec requires: range <= 65535
    /// @fc:spec ensures: result <= 65535
    /// @fc:spec ensures: implies(range == 0, result == 0)
    /// @fc:spec ensures: implies(range == 65535, result == 65535)
    /// @fc:spec ensures: implies(range > 0 && range < 65535, result == range - 1)
    static func shiftLooseBVarRange(_ range: UInt32) -> UInt32 {
        if range == 0 { return 0 }
        if range == 65535 { return 65535 }
        return range - 1
    }

    func computeExprMeta(_ expr: LeanExpr) -> UInt32 {
        switch expr {
            case .bvar(let idx):
                return UInt32(min(Int(Self.looseBVarMask), idx &+ 1))
            case .fvar(_, _, let type):
                return Self.hasFVarBit | (meta(type) & Self.hasLevelParamBit)
            case .sort(let lvl):
                return hasLevelParam(lvl) ? Self.hasLevelParamBit : 0
            case .const(_, let lvls):
                for l in lvls where hasLevelParam(l) { return Self.hasLevelParamBit }
                return 0
            case .app(let fn, let arg):
                let mf = meta(fn)
                let ma = meta(arg)
                return max(mf & Self.looseBVarMask, ma & Self.looseBVarMask) | ((mf | ma) & ~Self.looseBVarMask)
            case .lam(_, let dom, let body, _), .forallE(_, let dom, let body, _):
                let md = meta(dom)
                let mb = meta(body)
                let shifted = Self.shiftLooseBVarRange(mb & Self.looseBVarMask)
                return max(md & Self.looseBVarMask, shifted) | ((md | mb) & ~Self.looseBVarMask)
            case .letE(_, let ty, let val, let body):
                let mt = meta(ty)
                let mv = meta(val)
                let mb = meta(body)
                let shifted = Self.shiftLooseBVarRange(mb & Self.looseBVarMask)
                let lbr = max(max(mt & Self.looseBVarMask, mv & Self.looseBVarMask), shifted)
                return lbr | ((mt | mv | mb) & ~Self.looseBVarMask)
            case .proj(_, _, let s):
                return meta(s)
            case .litNat, .litStr:
                return 0
        }
    }
}
