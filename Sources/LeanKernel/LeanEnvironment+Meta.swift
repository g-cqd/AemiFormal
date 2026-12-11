internal import FormalSupport

extension LeanEnvironment {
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
                let bodyLBR = mb & Self.looseBVarMask
                let shifted = bodyLBR == 0 ? 0 : (bodyLBR == Self.looseBVarMask ? Self.looseBVarMask : bodyLBR - 1)
                return max(md & Self.looseBVarMask, shifted) | ((md | mb) & ~Self.looseBVarMask)
            case .letE(_, let ty, let val, let body):
                let mt = meta(ty)
                let mv = meta(val)
                let mb = meta(body)
                let bodyLBR = mb & Self.looseBVarMask
                let shifted = bodyLBR == 0 ? 0 : (bodyLBR == Self.looseBVarMask ? Self.looseBVarMask : bodyLBR - 1)
                let lbr = max(max(mt & Self.looseBVarMask, mv & Self.looseBVarMask), shifted)
                return lbr | ((mt | mv | mb) & ~Self.looseBVarMask)
            case .proj(_, _, let s):
                return meta(s)
            case .litNat, .litStr:
                return 0
        }
    }
}
