extension SMTSolver {
    // swiftlint:disable:next cyclomatic_complexity
    static func applyConstBound(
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

    static func bitsToUInt64(_ bits: [Bool]) -> UInt64 {
        var v: UInt64 = 0
        for i in 0 ..< min(64, bits.count) where bits[i] { v |= (UInt64(1) << i) }
        return v
    }

    static func signExtend(_ u: UInt64, width: Int) -> Int64 {
        guard width > 0, width < 64 else { return Int64(bitPattern: u) }
        let sh = 64 - width
        return Int64(bitPattern: u << sh) >> sh
    }

    static func compareEqualLiterals(_ lhs: SMTTerm, _ rhs: SMTTerm) -> Bool? {
        switch (lhs, rhs) {
            case (.boolLit(let a), .boolLit(let b)): return a == b
            case (.bvLit(let a), .bvLit(let b)): return a == b
            default: return nil
        }
    }
}
