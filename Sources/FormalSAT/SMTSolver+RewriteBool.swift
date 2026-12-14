internal import FormalSupport

extension SMTSolver {
    static let maxACFlatTerms = 64

    /// Iterative negation simplifier (ADR-0003: zero recursion), flattening `(not (=> A B))` into `(and A (not B))`.
    static func simplifyNot(
        _ id: Int,
        arena: inout RewriteArena,
        budget: inout Budget
    ) throws(SATError) -> Int {
        var antecedents: [Int] = []
        var cur = id
        while case .apply("=>", _, let inner) = arena.terms[cur], inner.count == 2 {
            do { try budget.consumeSteps(operation: "SMTSolver.simplifyNot") } catch { throw .limit(error) }
            antecedents.append(inner[0])
            cur = inner[1]
        }
        let negated: Int =
            switch arena.terms[cur] {
                case .boolLit(let b): arena.intern(.boolLit(!b))
                case .apply("not", _, let inner) where inner.count == 1: inner[0]
                default: arena.intern(.apply(op: "not", indices: [], args: [cur]))
            }
        guard !antecedents.isEmpty else { return negated }
        antecedents.append(negated)
        return try simplifyBoolAC(isAnd: true, args: antecedents, arena: &arena, budget: &budget)
    }

    /// Iterative McCarthy array read-over-write simplification (ADR-0003: zero recursion).
    static func simplifySelect(
        arrayID: Int,
        indexID: Int,
        arena: inout RewriteArena,
        budget: inout Budget
    ) throws(SATError) -> Int {
        var curArray = arrayID
        while case .apply("store", _, let sArgs) = arena.terms[curArray], sArgs.count == 3 {
            do { try budget.consumeSteps(operation: "SMTSolver.simplifySelect") } catch { throw .limit(error) }
            if sArgs[1] == indexID { return sArgs[2] }
            if let eq = arena.terms[sArgs[1]].equalLiteral(arena.terms[indexID]), !eq {
                curArray = sArgs[0]
                continue
            }
            break
        }
        return arena.intern(.apply(op: "select", indices: [], args: [curArray, indexID]))
    }

    static func simplifyBoolAC(
        isAnd: Bool,
        args: [Int],
        arena: inout RewriteArena,
        budget: inout Budget
    ) throws(SATError) -> Int {
        let op = isAnd ? "and" : "or"
        let identity = isAnd
        let absorbing = !isAnd
        var flat: [Int] = []
        var stack: [Int] = Array(args.reversed())
        while let cur = stack.popLast() {
            do { try budget.consumeSteps(operation: "SMTSolver.simplifyBoolAC") } catch { throw .limit(error) }
            if case .boolLit(let b) = arena.terms[cur] {
                if b == absorbing { return arena.intern(.boolLit(absorbing)) }
                continue
            }
            if case .apply(op, _, let sub) = arena.terms[cur], flat.count + stack.count + sub.count <= maxACFlatTerms {
                for s in sub.reversed() { stack.append(s) }
            } else {
                flat.append(cur)
            }
        }
        if flat.isEmpty { return arena.intern(.boolLit(identity)) }
        flat.sort()
        var unique: [Int] = []
        unique.reserveCapacity(flat.count)
        for id in flat where unique.last != id { unique.append(id) }
        if unique.count == 1 { return unique[0] }
        let idSet = Set(unique)
        for id in unique {
            if case .apply("not", _, let inner) = arena.terms[id], inner.count == 1, idSet.contains(inner[0]) {
                return arena.intern(.boolLit(absorbing))
            }
        }
        return arena.intern(.apply(op: op, indices: [], args: unique))
    }

    @inline(__always) static func maskForWidth(_ width: Int) -> UInt64 {
        width >= 64 ? UInt64.max : ((UInt64(1) << width) &- 1)
    }

    @inline(__always) static func bvToUInt64(_ bits: [Bool]) -> UInt64 {
        var v: UInt64 = 0
        for i in 0 ..< min(64, bits.count) where bits[i] { v |= (UInt64(1) << i) }
        return v
    }

    @inline(__always) static func uint64ToBV(_ v: UInt64, width: Int) -> [Bool] {
        var out = [Bool](repeating: false, count: width)
        for i in 0 ..< min(64, width) where (v & (UInt64(1) << i)) != 0 { out[i] = true }
        return out
    }

    @inline(__always) static func signExtend64(_ v: UInt64, width: Int) -> Int64 {
        guard width > 0, width < 64 else { return Int64(bitPattern: v) }
        let shift = 64 - width
        return Int64(bitPattern: v << shift) >> shift
    }
}
