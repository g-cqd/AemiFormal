internal import FormalSupport

extension LeanEnvironment {
    /// Reclaims transient proof-body expressions above `watermark` after verifying an opaque `#THM`.
    mutating func truncateBaseExprs(to watermark: Int) {
        guard watermark >= 0, watermark < exprs.count else { return }
        exprs.removeSubrange(watermark...)
        exprMeta.removeSubrange(watermark...)
    }

    /// Replaces a verified `#THM`'s stored proof-body index with a sentinel after verification.
    mutating func eraseVerifiedTheoremBody(named name: String) {
        guard case .theorem(let n, let params, let type, _) = declarations[name] else { return }
        declarations[name] = .theorem(name: n, levelParams: params, type: type, value: -1)
    }

    /// Temporarily unseals the base arena for appending the next streamed declaration batch.
    mutating func unsealForStreaming() {
        isSealed = false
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
