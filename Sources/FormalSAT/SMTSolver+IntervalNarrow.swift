extension SMTSolver {
    private struct VarRange {
        var nonNegative = false
        var maxUnsigned: UInt64?
    }

    private struct RelEdge {
        let loVar: String
        let hiVar: String
        let signed: Bool
    }

    private struct AddConstEdge {
        let dstVar: String
        let srcVar: String
        let addend: UInt64
        let width: Int
    }

    private struct IteEdge {
        let dstVar: String
        let thenVar: String
        let elseVar: String
    }

    /// Extracts provable upper-zero bit-width bounds `[varName: activeBits]` from positive top-level
    /// conjuncts of `assertions`. Any variable provably in `0 ... maxVal` can have bits
    /// `activeBits ..< width` fixed to `aig.falseLit` without changing satisfiability or models.
    // swiftlint:disable:next cyclomatic_complexity
    static func inferActiveBitWidths(
        terms: [SMTTerm],
        assertions: [Int],
        declared: [String: SMTSort]
    ) -> [String: Int] {
        var ranges: [String: VarRange] = [:]
        var edges: [RelEdge] = []
        var addEdges: [AddConstEdge] = []
        var iteEdges: [IteEdge] = []

        var stack = assertions
        while let id = stack.popLast() {
            guard id >= 0, id < terms.count else { continue }
            guard case .apply(let op, _, let args) = terms[id] else { continue }
            if op == "and" {
                stack.append(contentsOf: args)
                continue
            }
            if op == "not", args.count == 1, case .apply("=>", _, let imp) = terms[args[0]], imp.count == 2 {
                stack.append(imp[0])
                continue
            }
            guard args.count == 2 else { continue }
            recordBound(
                op: op,
                lhs: args[0],
                rhs: args[1],
                terms: terms,
                declared: declared,
                ranges: &ranges,
                edges: &edges,
                addEdges: &addEdges,
                iteEdges: &iteEdges
            )
        }

        propagateBounds(edges: edges, addEdges: addEdges, iteEdges: iteEdges, ranges: &ranges)

        var result: [String: Int] = [:]
        for (name, r) in ranges where r.nonNegative {
            guard case .bitVec(let w) = declared[name], w >= 32, w <= 64 else { continue }
            guard let maxU = r.maxUnsigned else { continue }
            let active = maxU == 0 ? 1 : (64 - maxU.leadingZeroBitCount)
            if active < w {
                result[name] = active
            }
        }
        return result
    }

    // swiftlint:disable:next cyclomatic_complexity
    private static func propagateBounds(
        edges: [RelEdge],
        addEdges: [AddConstEdge],
        iteEdges: [IteEdge],
        ranges: inout [String: VarRange]
    ) {
        // Fixed-point propagation across variable inequalities, `=`, `bvadd`, and `ite` merges.
        for _ in 0 ..< 12 {
            var changed = false
            for edge in edges {
                let lo = ranges[edge.loVar] ?? VarRange()
                var hi = ranges[edge.hiVar] ?? VarRange()
                if edge.signed {
                    if lo.nonNegative && !hi.nonNegative {
                        hi.nonNegative = true
                        ranges[edge.hiVar] = hi
                        changed = true
                    }
                    if lo.nonNegative, let hiMax = hi.maxUnsigned {
                        var updLo = ranges[edge.loVar] ?? VarRange()
                        if updLo.maxUnsigned == nil || hiMax < (updLo.maxUnsigned ?? UInt64.max) {
                            updLo.maxUnsigned = hiMax
                            ranges[edge.loVar] = updLo
                            changed = true
                        }
                    }
                } else if let hiMax = hi.maxUnsigned {
                    var updLo = ranges[edge.loVar] ?? VarRange()
                    updLo.nonNegative = true
                    if updLo.maxUnsigned == nil || hiMax < (updLo.maxUnsigned ?? UInt64.max) {
                        updLo.maxUnsigned = hiMax
                        ranges[edge.loVar] = updLo
                        changed = true
                    }
                }
            }
            for ae in addEdges {
                guard let srcR = ranges[ae.srcVar], srcR.nonNegative, let sMax = srcR.maxUnsigned else { continue }
                let (sum, ovf) = sMax.addingReportingOverflow(ae.addend)
                let mask: UInt64 = ae.width >= 64 ? UInt64.max : ((UInt64(1) << ae.width) - 1)
                guard !ovf, sum <= mask else { continue }
                var dstR = ranges[ae.dstVar] ?? VarRange()
                if !dstR.nonNegative || sum < (dstR.maxUnsigned ?? UInt64.max) {
                    dstR.nonNegative = true
                    dstR.maxUnsigned = min(dstR.maxUnsigned ?? sum, sum)
                    ranges[ae.dstVar] = dstR
                    changed = true
                }
            }
            for ie in iteEdges {
                guard let tR = ranges[ie.thenVar], tR.nonNegative, let tMax = tR.maxUnsigned,
                    let eR = ranges[ie.elseVar], eR.nonNegative, let eMax = eR.maxUnsigned
                else { continue }
                let m = max(tMax, eMax)
                var dstR = ranges[ie.dstVar] ?? VarRange()
                if !dstR.nonNegative || m < (dstR.maxUnsigned ?? UInt64.max) {
                    dstR.nonNegative = true
                    dstR.maxUnsigned = min(dstR.maxUnsigned ?? m, m)
                    ranges[ie.dstVar] = dstR
                    changed = true
                }
            }
            if !changed { break }
        }
    }

    // swiftlint:disable:next cyclomatic_complexity function_parameter_count
    private static func recordBound(
        op: String,
        lhs: Int,
        rhs: Int,
        terms: [SMTTerm],
        declared: [String: SMTSort],
        ranges: inout [String: VarRange],
        edges: inout [RelEdge],
        addEdges: inout [AddConstEdge],
        iteEdges: inout [IteEdge]
    ) {
        if case .symbol(let a) = terms[lhs], case .symbol(let b) = terms[rhs],
            case .bitVec = declared[a], case .bitVec = declared[b]
        {
            switch op {
                case "=":
                    edges.append(RelEdge(loVar: a, hiVar: b, signed: false))
                    edges.append(RelEdge(loVar: b, hiVar: a, signed: false))
                case "bvsle", "bvslt": edges.append(RelEdge(loVar: a, hiVar: b, signed: true))
                case "bvsge", "bvsgt": edges.append(RelEdge(loVar: b, hiVar: a, signed: true))
                case "bvule", "bvult": edges.append(RelEdge(loVar: a, hiVar: b, signed: false))
                case "bvuge", "bvugt": edges.append(RelEdge(loVar: b, hiVar: a, signed: false))
                default: break
            }
            return
        }
        if op == "=", case .symbol(let dst) = terms[lhs], case .bitVec(let w) = declared[dst], w <= 64 {
            recordEqExprBound(
                dst: dst,
                width: w,
                rhs: rhs,
                terms: terms,
                declared: declared,
                addEdges: &addEdges,
                iteEdges: &iteEdges
            )
        } else if op == "=", case .symbol(let dst) = terms[rhs], case .bitVec(let w) = declared[dst], w <= 64 {
            recordEqExprBound(
                dst: dst,
                width: w,
                rhs: lhs,
                terms: terms,
                declared: declared,
                addEdges: &addEdges,
                iteEdges: &iteEdges
            )
        }
        if case .symbol(let name) = terms[lhs], case .bvLit(let bits) = terms[rhs],
            case .bitVec(let w) = declared[name], w == bits.count, w <= 64
        {
            applyConstBound(op: op, name: name, bits: bits, reversed: false, ranges: &ranges)
        } else if case .bvLit(let bits) = terms[lhs], case .symbol(let name) = terms[rhs],
            case .bitVec(let w) = declared[name], w == bits.count, w <= 64
        {
            applyConstBound(op: op, name: name, bits: bits, reversed: true, ranges: &ranges)
        }
    }

    // swiftlint:disable:next function_parameter_count
    private static func recordEqExprBound(
        dst: String,
        width: Int,
        rhs: Int,
        terms: [SMTTerm],
        declared: [String: SMTSort],
        addEdges: inout [AddConstEdge],
        iteEdges: inout [IteEdge]
    ) {
        guard case .apply(let op, _, let args) = terms[rhs] else { return }
        if op == "bvadd", args.count == 2 {
            if case .symbol(let s) = terms[args[0]], case .bvLit(let bits) = terms[args[1]],
                case .bitVec = declared[s], bits.count == width
            {
                addEdges.append(AddConstEdge(dstVar: dst, srcVar: s, addend: bitsToUInt64(bits), width: width))
            } else if case .bvLit(let bits) = terms[args[0]], case .symbol(let s) = terms[args[1]],
                case .bitVec = declared[s], bits.count == width
            {
                addEdges.append(AddConstEdge(dstVar: dst, srcVar: s, addend: bitsToUInt64(bits), width: width))
            }
        } else if op == "ite", args.count == 3,
            case .symbol(let t) = terms[args[1]], case .symbol(let e) = terms[args[2]],
            case .bitVec = declared[t], case .bitVec = declared[e]
        {
            iteEdges.append(IteEdge(dstVar: dst, thenVar: t, elseVar: e))
        }
    }

    // swiftlint:disable:next cyclomatic_complexity
    private static func applyConstBound(
        op: String,
        name: String,
        bits: [Bool],
        reversed: Bool,
        ranges: inout [String: VarRange]
    ) {
        let u = bitsToUInt64(bits)
        let s = signExtend(u, width: bits.count)
        let normOp: String =
            if !reversed {
                op
            } else {
                switch op {
                    case "bvsle": "bvsge"
                    case "bvslt": "bvsgt"
                    case "bvsge": "bvsle"
                    case "bvsgt": "bvslt"
                    case "bvule": "bvuge"
                    case "bvult": "bvugt"
                    case "bvuge": "bvule"
                    case "bvugt": "bvult"
                    default: op
                }
            }
        var r = ranges[name] ?? VarRange()
        switch normOp {
            case "=":
                r.nonNegative = true
                r.maxUnsigned = min(r.maxUnsigned ?? u, u)
            case "bvsge":
                if s >= 0 { r.nonNegative = true }
            case "bvsgt":
                if s >= -1 { r.nonNegative = true }
            case "bvsle":
                if s >= 0 {
                    let cap = UInt64(s)
                    r.maxUnsigned = min(r.maxUnsigned ?? cap, cap)
                }
            case "bvslt":
                if s > 0 {
                    let cap = UInt64(s - 1)
                    r.maxUnsigned = min(r.maxUnsigned ?? cap, cap)
                }
            case "bvule":
                r.nonNegative = true
                r.maxUnsigned = min(r.maxUnsigned ?? u, u)
            case "bvult":
                if u > 0 {
                    r.nonNegative = true
                    r.maxUnsigned = min(r.maxUnsigned ?? (u - 1), u - 1)
                }
            default:
                return
        }
        ranges[name] = r
    }

    private static func bitsToUInt64(_ bits: [Bool]) -> UInt64 {
        var v: UInt64 = 0
        for i in 0 ..< min(64, bits.count) where bits[i] { v |= (UInt64(1) << i) }
        return v
    }

    private static func signExtend(_ u: UInt64, width: Int) -> Int64 {
        guard width > 0, width < 64 else { return Int64(bitPattern: u) }
        let sh = 64 - width
        return Int64(bitPattern: u << sh) >> sh
    }
}
