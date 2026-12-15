internal import TLACore

extension TLAPSChecker {
    // swiftlint:disable:next cyclomatic_complexity
    static func extractAtomicBound(
        op: TLAExpr.BinaryOp,
        lhs: Int,
        rhs: Int,
        module: TLAModule,
        map: inout [String: ZInterval],
        rels: inout [VarRel]
    ) {
        if op == .mem, let v = varKey(lhs, module: module),
            case .binary(.range, let loID, let hiID) = module.exprs[rhs],
            let lo = evalConstIntIterative(loID, module: module), let hi = evalConstIntIterative(hiID, module: module)
        {
            map[v, default: ZInterval()].tightenLo(lo)
            map[v, default: ZInterval()].tightenHi(hi)
            return
        }
        if let (v, off) = linearVar(lhs, module: module), let c = evalConstIntIterative(rhs, module: module) {
            applyConstOp(op: op, varKey: v, offset: off, constant: c, map: &map)
            return
        }
        if let c = evalConstIntIterative(lhs, module: module), let (v, off) = linearVar(rhs, module: module) {
            let flipped: TLAExpr.BinaryOp? =
                switch op {
                    case .eq: .eq
                    case .le: .ge
                    case .lt: .gt
                    case .ge: .le
                    case .gt: .lt
                    default: nil
                }
            if let flipped { applyConstOp(op: flipped, varKey: v, offset: off, constant: c, map: &map) }
            return
        }
        if let (vl, offL) = linearVar(lhs, module: module), let (vr, offR) = linearVar(rhs, module: module) {
            let diff = offR &- offL
            switch op {
                case .eq: rels.append(.eq(lhs: vl, rhs: vr, offset: diff))
                case .le: rels.append(.le(lhs: vl, rhs: vr, offset: diff))
                case .lt: rels.append(.le(lhs: vl, rhs: vr, offset: diff &- 1))
                case .ge: rels.append(.le(lhs: vr, rhs: vl, offset: -diff))
                case .gt: rels.append(.le(lhs: vr, rhs: vl, offset: (-diff) &- 1))
                default: break
            }
            return
        }
        // Propagate sound Z-intervals across `y = expr` (e.g., `y = x \div 32`, Report #18 §6).
        if op == .eq {
            if let vl = varKey(lhs, module: module) {
                rels.append(.eqExpr(lhs: vl, rhsExpr: rhs))
            } else if let vr = varKey(rhs, module: module) {
                rels.append(.eqExpr(lhs: vr, rhsExpr: lhs))
            }
        }
    }

    private static func applyConstOp(
        op: TLAExpr.BinaryOp,
        varKey: String,
        offset: Int64,
        constant c: Int64,
        map: inout [String: ZInterval]
    ) {
        let target = c &- offset
        switch op {
            case .eq:
                map[varKey, default: ZInterval()].tightenLo(target)
                map[varKey, default: ZInterval()].tightenHi(target)
            case .ge: map[varKey, default: ZInterval()].tightenLo(target)
            case .gt: map[varKey, default: ZInterval()].tightenLo(target &+ 1)
            case .le: map[varKey, default: ZInterval()].tightenHi(target)
            case .lt: map[varKey, default: ZInterval()].tightenHi(target &- 1)
            default: break
        }
    }

    static func propagateRelations(_ rels: [VarRel], module: TLAModule, into map: inout [String: ZInterval]) {
        guard !rels.isEmpty else { return }
        for _ in 0 ..< 8 {
            var changed = false
            for rel in rels {
                switch rel {
                    case .eq(let l, let r, let off):
                        changed = tightenPair(from: r, to: l, offset: off, map: &map) || changed
                        changed = tightenPair(from: l, to: r, offset: -off, map: &map) || changed
                    case .le(let l, let r, let off):
                        if let llo = map[l]?.lo {
                            let v = llo &- off
                            if map[r]?.lo == nil || v > map[r]!.lo! {
                                map[r, default: ZInterval()].tightenLo(v)
                                changed = true
                            }
                        }
                        if let rhi = map[r]?.hi {
                            let v = rhi &+ off
                            if map[l]?.hi == nil || v < map[l]!.hi! {
                                map[l, default: ZInterval()].tightenHi(v)
                                changed = true
                            }
                        }
                    case .eqExpr(let dst, let rhsExpr):
                        if let iv = evalBoundedIntervalIterative(rhsExpr, module: module, map: map) {
                            if map[dst]?.lo == nil || iv.lo > map[dst]!.lo! {
                                map[dst, default: ZInterval()].tightenLo(iv.lo)
                                changed = true
                            }
                            if map[dst]?.hi == nil || iv.hi < map[dst]!.hi! {
                                map[dst, default: ZInterval()].tightenHi(iv.hi)
                                changed = true
                            }
                        }
                }
            }
            if !changed { break }
        }
    }

    private static func tightenPair(from src: String, to dst: String, offset: Int64, map: inout [String: ZInterval])
        -> Bool
    {
        var changed = false
        if let slo = map[src]?.lo {
            let v = slo &+ offset
            if map[dst]?.lo == nil || v > map[dst]!.lo! {
                map[dst, default: ZInterval()].tightenLo(v)
                changed = true
            }
        }
        if let shi = map[src]?.hi {
            let v = shi &+ offset
            if map[dst]?.hi == nil || v < map[dst]!.hi! {
                map[dst, default: ZInterval()].tightenHi(v)
                changed = true
            }
        }
        return changed
    }

    static func varKey(_ id: Int, module: TLAModule) -> String? {
        guard id >= 0, id < module.exprs.count else { return nil }
        switch module.exprs[id] {
            case .ident(let n) where module.variables.contains(n): return n
            case .primed(let n) where module.variables.contains(n): return "\(n)'"
            default: return nil
        }
    }

    private static func linearVar(_ id: Int, module: TLAModule) -> (String, Int64)? {
        if let v = varKey(id, module: module) { return (v, 0) }
        guard id >= 0, id < module.exprs.count, case .binary(let op, let l, let r) = module.exprs[id] else {
            return nil
        }
        if op == .add {
            if let v = varKey(l, module: module), let c = evalConstIntIterative(r, module: module) { return (v, c) }
            if let c = evalConstIntIterative(l, module: module), let v = varKey(r, module: module) { return (v, c) }
        } else if op == .sub {
            if let v = varKey(l, module: module), let c = evalConstIntIterative(r, module: module) { return (v, -c) }
        }
        return nil
    }

    static func evalConstIntIterative(_ root: Int, module: TLAModule) -> Int64? {
        enum Frame {
            case visit(Int)
            case neg
            case add
            case sub
        }
        var work: [Frame] = [.visit(root)]
        var vals: [Int64] = []
        var steps = 0
        while let f = work.popLast() {
            steps += 1
            if steps > 64 { return nil }
            switch f {
                case .visit(let id):
                    guard id >= 0, id < module.exprs.count else { return nil }
                    switch module.exprs[id] {
                        case .int(let n): vals.append(Int64(n))
                        case .unary(.negate, let inner):
                            work.append(.neg)
                            work.append(.visit(inner))
                        case .binary(.add, let l, let r):
                            work.append(.add)
                            work.append(.visit(r))
                            work.append(.visit(l))
                        case .binary(.sub, let l, let r):
                            work.append(.sub)
                            work.append(.visit(r))
                            work.append(.visit(l))
                        default: return nil
                    }
                case .neg:
                    guard let a = vals.popLast() else { return nil }
                    vals.append(-a)
                case .add:
                    guard let r = vals.popLast(), let l = vals.popLast() else { return nil }
                    vals.append(l &+ r)
                case .sub:
                    guard let r = vals.popLast(), let l = vals.popLast() else { return nil }
                    vals.append(l &- r)
            }
        }
        return vals.count == 1 ? vals[0] : nil
    }
}
