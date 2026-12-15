internal import TLACore

extension TLAPSChecker {
    private static func floorDiv(_ a: Int64, _ b: Int64) -> Int64 {
        let q = a / b
        let r = a % b
        return (r != 0 && ((r < 0) != (b < 0))) ? q - 1 : q
    }

    /// Soundly evaluates a finite closed Z-interval `[lo, hi]` for `root` given currently-known
    /// variable bounds in `map` (strictly iterative, overflow-checked, divisor strictly > 0 for div/mod).
    static func evalBoundedIntervalIterative(
        _ root: Int,
        module: TLAModule,
        map: [String: ZInterval]
    ) -> (lo: Int64, hi: Int64)? {
        enum Frame {
            case visit(Int)
            case neg
            case bin(TLAExpr.BinaryOp)
        }
        var work: [Frame] = [.visit(root)]
        var vals: [(lo: Int64, hi: Int64)] = []
        var steps = 0
        while let frame = work.popLast() {
            steps += 1
            if steps > 64 { return nil }
            switch frame {
                case .visit(let id):
                    guard id >= 0, id < module.exprs.count else { return nil }
                    switch module.exprs[id] {
                        case .int(let n): vals.append((Int64(n), Int64(n)))
                        case .ident, .primed:
                            guard let key = varKey(id, module: module),
                                let iv = map[key], let lo = iv.lo, let hi = iv.hi, lo <= hi
                            else { return nil }
                            vals.append((lo, hi))
                        case .unary(.negate, let inner):
                            work.append(.neg)
                            work.append(.visit(inner))
                        case .binary(let op, let l, let r)
                        where op == .add || op == .sub || op == .mul || op == .div || op == .mod:
                            work.append(.bin(op))
                            work.append(.visit(r))
                            work.append(.visit(l))
                        default: return nil
                    }
                case .neg:
                    guard let a = vals.popLast(), a.lo > Int64.min, a.hi > Int64.min else { return nil }
                    vals.append((-a.hi, -a.lo))
                case .bin(let op):
                    guard let b = vals.popLast(), let a = vals.popLast(),
                        let res = evalIntervalBinOp(op, a: a, b: b)
                    else { return nil }
                    vals.append(res)
            }
        }
        return vals.count == 1 ? vals[0] : nil
    }

    private static func evalIntervalBinOp(
        _ op: TLAExpr.BinaryOp,
        a: (lo: Int64, hi: Int64),
        b: (lo: Int64, hi: Int64)
    ) -> (lo: Int64, hi: Int64)? {
        switch op {
            case .add:
                let (lo, o1) = a.lo.addingReportingOverflow(b.lo)
                let (hi, o2) = a.hi.addingReportingOverflow(b.hi)
                return (o1 || o2) ? nil : (lo, hi)
            case .sub:
                let (lo, o1) = a.lo.subtractingReportingOverflow(b.hi)
                let (hi, o2) = a.hi.subtractingReportingOverflow(b.lo)
                return (o1 || o2) ? nil : (lo, hi)
            case .mul:
                let c1 = a.lo.multipliedReportingOverflow(by: b.lo)
                let c2 = a.lo.multipliedReportingOverflow(by: b.hi)
                let c3 = a.hi.multipliedReportingOverflow(by: b.lo)
                let c4 = a.hi.multipliedReportingOverflow(by: b.hi)
                if c1.overflow || c2.overflow || c3.overflow || c4.overflow { return nil }
                return (
                    min(min(c1.partialValue, c2.partialValue), min(c3.partialValue, c4.partialValue)),
                    max(max(c1.partialValue, c2.partialValue), max(c3.partialValue, c4.partialValue))
                )
            case .div:
                guard b.lo > 0 else { return nil }
                let q1 = floorDiv(a.lo, b.lo)
                let q2 = floorDiv(a.lo, b.hi)
                let q3 = floorDiv(a.hi, b.lo)
                let q4 = floorDiv(a.hi, b.hi)
                return (min(min(q1, q2), min(q3, q4)), max(max(q1, q2), max(q3, q4)))
            case .mod:
                guard b.lo > 0 else { return nil }
                return (0, b.hi - 1)
            default:
                return nil
        }
    }
}
