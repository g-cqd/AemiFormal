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

        var stack = assertions
        while let id = stack.popLast() {
            guard id >= 0, id < terms.count else { continue }
            guard case .apply(let op, _, let args) = terms[id] else { continue }
            if op == "and" {
                stack.append(contentsOf: args)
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
                edges: &edges
            )
        }

        // Fixed-point propagation across variable-to-variable inequalities (e.g. workers <= total <= 10^9).
        for _ in 0 ..< 6 {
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
            if !changed { break }
        }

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

    // swiftlint:disable:next cyclomatic_complexity function_parameter_count
    private static func recordBound(
        op: String,
        lhs: Int,
        rhs: Int,
        terms: [SMTTerm],
        declared: [String: SMTSort],
        ranges: inout [String: VarRange],
        edges: inout [RelEdge]
    ) {
        if case .symbol(let a) = terms[lhs], case .symbol(let b) = terms[rhs],
            case .bitVec = declared[a], case .bitVec = declared[b]
        {
            switch op {
                case "bvsle", "bvslt": edges.append(RelEdge(loVar: a, hiVar: b, signed: true))
                case "bvsge", "bvsgt": edges.append(RelEdge(loVar: b, hiVar: a, signed: true))
                case "bvule", "bvult": edges.append(RelEdge(loVar: a, hiVar: b, signed: false))
                case "bvuge", "bvugt": edges.append(RelEdge(loVar: b, hiVar: a, signed: false))
                default: break
            }
            return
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
