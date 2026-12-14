internal import FormalSupport

extension SMTSolver {
    // swiftlint:disable:next cyclomatic_complexity
    static func simplifyBVApply(
        op: String,
        args: [Int],
        arena: inout RewriteArena,
        budget: inout Budget
    ) throws(SATError) -> Int? {
        switch op {
            case "bvnot":
                guard args.count == 1 else { return nil }
                switch arena.terms[args[0]] {
                    case .bvLit(let bits): return arena.intern(.bvLit(bits.map { !$0 }))
                    case .apply("bvnot", _, let inner) where inner.count == 1: return inner[0]
                    default: return nil
                }
            case "bvneg":
                guard args.count == 1 else { return nil }
                switch arena.terms[args[0]] {
                    case .bvLit(let bits) where bits.count <= 64:
                        let v = bvToUInt64(bits)
                        return arena.intern(.bvLit(uint64ToBV((0 &- v) & maskForWidth(bits.count), width: bits.count)))
                    case .apply("bvneg", _, let inner) where inner.count == 1: return inner[0]
                    default: return nil
                }
            case "bvsub":
                guard args.count == 2 else { return nil }
                if case .bvLit(let a) = arena.terms[args[0]], case .bvLit(let b) = arena.terms[args[1]],
                    a.count == b.count, a.count <= 64
                {
                    let res = (bvToUInt64(a) &- bvToUInt64(b)) & maskForWidth(a.count)
                    return arena.intern(.bvLit(uint64ToBV(res, width: a.count)))
                }
                if case .bvLit(let b) = arena.terms[args[1]], b.allSatisfy({ !$0 }) { return args[0] }
                if case .bvLit(let a) = arena.terms[args[0]], a.allSatisfy({ !$0 }) {
                    return arena.intern(.apply(op: "bvneg", indices: [], args: [args[1]]))
                }
                if args[0] == args[1], let w = knownBVWidth(args[0], arena: arena) {
                    return arena.intern(.bvLit([Bool](repeating: false, count: w)))
                }
                return nil
            case "bvadd":
                return try simplifyBVAdd(args: args, arena: &arena, budget: &budget)
            case "bvmul":
                return try simplifyBVMul(args: args, arena: &arena, budget: &budget)
            case "bvand", "bvor", "bvxor":
                return try simplifyBVBitwiseAC(op: op, args: args, arena: &arena, budget: &budget)
            case "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge":
                return simplifyBVCompare(op: op, args: args, arena: &arena)
            default:
                return nil
        }
    }

    private static func simplifyBVAdd(
        args: [Int],
        arena: inout RewriteArena,
        budget: inout Budget
    ) throws(SATError) -> Int? {
        guard args.count >= 2 else { return nil }
        var flat: [Int] = []
        var stack: [Int] = Array(args.reversed())
        var constSum: UInt64 = 0
        var width: Int?
        var hasConst = false
        while let cur = stack.popLast() {
            do { try budget.consumeSteps(operation: "SMTSolver.simplifyBVAdd") } catch { throw .limit(error) }
            if case .apply("bvadd", _, let sub) = arena.terms[cur], sub.count >= 2,
                flat.count + stack.count + sub.count <= maxACFlatTerms
            {
                for s in sub.reversed() { stack.append(s) }
            } else if case .bvLit(let bits) = arena.terms[cur], bits.count <= 64 {
                if let prevW = width, prevW != bits.count { return nil }
                width = bits.count
                constSum &+= bvToUInt64(bits)
                hasConst = true
            } else {
                flat.append(cur)
            }
        }
        if let w = width { constSum &= maskForWidth(w) }
        if flat.isEmpty, let w = width {
            return arena.intern(.bvLit(uint64ToBV(constSum, width: w)))
        }
        flat.sort()
        if hasConst, let w = width, constSum != 0 {
            flat.append(arena.intern(.bvLit(uint64ToBV(constSum, width: w))))
        }
        return rebuildLeftAssoc(op: "bvadd", items: flat, arena: &arena)
    }

    private static func simplifyBVMul(
        args: [Int],
        arena: inout RewriteArena,
        budget: inout Budget
    ) throws(SATError) -> Int? {
        guard args.count >= 2 else { return nil }
        var flat: [Int] = []
        var stack: [Int] = Array(args.reversed())
        var constProd: UInt64 = 1
        var width: Int?
        var hasConst = false
        while let cur = stack.popLast() {
            do { try budget.consumeSteps(operation: "SMTSolver.simplifyBVMul") } catch { throw .limit(error) }
            if case .apply("bvmul", _, let sub) = arena.terms[cur], sub.count >= 2,
                flat.count + stack.count + sub.count <= maxACFlatTerms
            {
                for s in sub.reversed() { stack.append(s) }
            } else if case .bvLit(let bits) = arena.terms[cur], bits.count <= 64 {
                if let prevW = width, prevW != bits.count { return nil }
                width = bits.count
                constProd &*= bvToUInt64(bits)
                hasConst = true
            } else {
                flat.append(cur)
            }
        }
        if let w = width {
            constProd &= maskForWidth(w)
            if hasConst && constProd == 0 {
                return arena.intern(.bvLit([Bool](repeating: false, count: w)))
            }
            if flat.isEmpty {
                return arena.intern(.bvLit(uint64ToBV(constProd, width: w)))
            }
        }
        flat.sort()
        if hasConst, let w = width, constProd != 1 {
            flat.append(arena.intern(.bvLit(uint64ToBV(constProd, width: w))))
        }
        return rebuildLeftAssoc(op: "bvmul", items: flat, arena: &arena)
    }

    // swiftlint:disable:next cyclomatic_complexity
    private static func simplifyBVBitwiseAC(
        op: String,
        args: [Int],
        arena: inout RewriteArena,
        budget: inout Budget
    ) throws(SATError) -> Int? {
        guard args.count >= 2 else { return nil }
        var flat: [Int] = []
        var stack: [Int] = Array(args.reversed())
        var width: Int?
        var constAcc: UInt64?
        while let cur = stack.popLast() {
            do { try budget.consumeSteps(operation: "SMTSolver.simplifyBVBitwise") } catch { throw .limit(error) }
            if case .apply(op, _, let sub) = arena.terms[cur], sub.count >= 2,
                flat.count + stack.count + sub.count <= maxACFlatTerms
            {
                for s in sub.reversed() { stack.append(s) }
            } else if case .bvLit(let bits) = arena.terms[cur], bits.count <= 64 {
                if let prevW = width, prevW != bits.count { return nil }
                width = bits.count
                let v = bvToUInt64(bits)
                if let prev = constAcc {
                    constAcc = op == "bvand" ? (prev & v) : (op == "bvor" ? (prev | v) : (prev ^ v))
                } else {
                    constAcc = v
                }
            } else {
                flat.append(cur)
            }
        }
        if let w = width, let c = constAcc {
            let mask = maskForWidth(w)
            let masked = c & mask
            if op == "bvand" && masked == 0 { return arena.intern(.bvLit([Bool](repeating: false, count: w))) }
            if op == "bvor" && masked == mask { return arena.intern(.bvLit([Bool](repeating: true, count: w))) }
            if flat.isEmpty { return arena.intern(.bvLit(uint64ToBV(masked, width: w))) }
            constAcc = masked
        }
        flat.sort()
        var dedup: [Int] = []
        dedup.reserveCapacity(flat.count)
        if op == "bvxor" {
            var i = 0
            while i < flat.count {
                if i + 1 < flat.count && flat[i] == flat[i + 1] {
                    i += 2
                } else {
                    dedup.append(flat[i])
                    i += 1
                }
            }
        } else {
            for id in flat where dedup.last != id { dedup.append(id) }
        }
        if let w = width, let c = constAcc {
            let mask = maskForWidth(w)
            let isIdentity = (op == "bvand" && c == mask) || ((op == "bvor" || op == "bvxor") && c == 0)
            if !isIdentity { dedup.append(arena.intern(.bvLit(uint64ToBV(c, width: w)))) }
        }
        if dedup.isEmpty, let w = width {
            return arena.intern(.bvLit([Bool](repeating: false, count: w)))
        }
        return rebuildLeftAssoc(op: op, items: dedup, arena: &arena)
    }

    private static func simplifyBVCompare(op: String, args: [Int], arena: inout RewriteArena) -> Int? {
        guard args.count == 2 else { return nil }
        if args[0] == args[1] {
            return arena.intern(.boolLit(op == "bvule" || op == "bvuge" || op == "bvsle" || op == "bvsge"))
        }
        guard case .bvLit(let a) = arena.terms[args[0]], case .bvLit(let b) = arena.terms[args[1]],
            a.count == b.count, a.count <= 64
        else { return nil }
        let ua = bvToUInt64(a)
        let ub = bvToUInt64(b)
        let sa = signExtend64(ua, width: a.count)
        let sb = signExtend64(ub, width: b.count)
        let res: Bool =
            switch op {
                case "bvult": ua < ub
                case "bvule": ua <= ub
                case "bvugt": ua > ub
                case "bvuge": ua >= ub
                case "bvslt": sa < sb
                case "bvsle": sa <= sb
                case "bvsgt": sa > sb
                case "bvsge": sa >= sb
                default: false
            }
        return arena.intern(.boolLit(res))
    }

    private static func rebuildLeftAssoc(op: String, items: [Int], arena: inout RewriteArena) -> Int? {
        guard var acc = items.first else { return nil }
        for i in 1 ..< items.count { acc = arena.intern(.apply(op: op, indices: [], args: [acc, items[i]])) }
        return acc
    }

    private static func knownBVWidth(_ id: Int, arena: RewriteArena) -> Int? {
        if case .bvLit(let bits) = arena.terms[id] { return bits.count }
        return nil
    }
}
