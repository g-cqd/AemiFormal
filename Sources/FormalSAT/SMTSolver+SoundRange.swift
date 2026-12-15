internal import FormalSupport

extension SMTSolver {
    /// Sound non-negative interval upper-bit narrowing on declared BitVec variables: fixes upper
    /// bits `activeBits ..< width` to constant `0` ONLY when provably `0 <=_u v < 2^activeBits`.
    struct SoundVarBound {
        var nonNegative = false
        var maxUnsigned: UInt64?
    }

    private struct BoundEdge {
        let loVar: String
        let hiVar: String
        let kind: EdgeKind
    }

    private enum EdgeKind {
        case ule
        case sle
        case eq
    }

    /// Populates `evalCtx.env` for all non-definitional declarations, applying sound zero-extend
    /// active-width narrowing whenever `ufDefs` is empty.
    // swiftlint:disable:next function_parameter_count
    static func populateDeclaredEnv(
        sortedDecls: [(key: String, value: SMTSort)],
        definedNames: Set<String>,
        terms: [SMTTerm],
        remainingAssertions: [Int],
        active: ActiveState,
        evalCtx: inout EvalContext
    ) throws(SATError) {
        let activeWidths: [String: Int] =
            (!evalCtx.blaster.aig.solver.recordProof && active.ufDefs.isEmpty)
            ? inferSoundActiveBitWidths(terms: terms, assertions: remainingAssertions, declared: active.declared) : [:]
        for (name, sort) in sortedDecls where !definedNames.contains(name) {
            switch sort {
                case .bool:
                    evalCtx.env[name] = .bool(try evalCtx.blaster.aig.freshLiteral(budget: &evalCtx.budget))
                case .bitVec(let w):
                    if let activeW = activeWidths[name], activeW < w {
                        var bits = try evalCtx.blaster.freshBV(width: activeW, budget: &evalCtx.budget)
                        bits.append(
                            contentsOf: [SATLiteral](repeating: evalCtx.blaster.aig.falseLit, count: w - activeW)
                        )
                        evalCtx.env[name] = .bv(bits)
                    } else {
                        evalCtx.env[name] = .bv(try evalCtx.blaster.freshBV(width: w, budget: &evalCtx.budget))
                    }
                case .array(let idx, let elem):
                    evalCtx.env[name] = .array(evalCtx.theory.freshArray(index: idx, element: elem))
            }
        }
    }

    static func inferSoundActiveBitWidths(
        terms: [SMTTerm],
        assertions: [Int],
        declared: [String: SMTSort]
    ) -> [String: Int] {
        var bounds: [String: SoundVarBound] = [:]
        var edges: [BoundEdge] = []
        var stack = assertions
        var visited = 0
        while let id = stack.popLast(), visited < 4096 {
            visited += 1
            guard id >= 0, id < terms.count, case .apply(let op, _, let args) = terms[id] else { continue }
            if op == "and" {
                stack.append(contentsOf: args)
                continue
            }
            if op == "not", args.count == 1, case .apply("=>", _, let imp) = terms[args[0]], imp.count == 2 {
                stack.append(imp[0])
                continue
            }
            guard args.count == 2 else { continue }
            collectSoundBound(
                op: op,
                lhs: args[0],
                rhs: args[1],
                terms: terms,
                declared: declared,
                bounds: &bounds,
                edges: &edges
            )
        }
        propagateSoundBounds(edges: edges, bounds: &bounds)
        var active: [String: Int] = [:]
        for (name, b) in bounds where b.nonNegative {
            guard case .bitVec(let w) = declared[name], w >= 16, w <= 64, let maxU = b.maxUnsigned else { continue }
            let bits = maxU == 0 ? 1 : (64 - maxU.leadingZeroBitCount)
            if bits < w { active[name] = bits }
        }
        return active
    }

    // swiftlint:disable:next cyclomatic_complexity function_parameter_count
    private static func collectSoundBound(
        op: String,
        lhs: Int,
        rhs: Int,
        terms: [SMTTerm],
        declared: [String: SMTSort],
        bounds: inout [String: SoundVarBound],
        edges: inout [BoundEdge]
    ) {
        guard lhs >= 0, lhs < terms.count, rhs >= 0, rhs < terms.count else { return }
        switch (terms[lhs], terms[rhs]) {
            case (.symbol(let name), .bvLit(let bits)) where isBitVec(name, width: bits.count, declared: declared):
                applySoundConstBound(op: op, name: name, bits: bits, reversed: false, bounds: &bounds)
            case (.bvLit(let bits), .symbol(let name)) where isBitVec(name, width: bits.count, declared: declared):
                applySoundConstBound(op: op, name: name, bits: bits, reversed: true, bounds: &bounds)
            case (.symbol(let a), .symbol(let b)) where sameBitVecSort(a, b, declared: declared):
                switch op {
                    case "=": edges.append(BoundEdge(loVar: a, hiVar: b, kind: .eq))
                    case "bvule", "bvult": edges.append(BoundEdge(loVar: a, hiVar: b, kind: .ule))
                    case "bvuge", "bvugt": edges.append(BoundEdge(loVar: b, hiVar: a, kind: .ule))
                    case "bvsle", "bvslt": edges.append(BoundEdge(loVar: a, hiVar: b, kind: .sle))
                    case "bvsge", "bvsgt": edges.append(BoundEdge(loVar: b, hiVar: a, kind: .sle))
                    default: break
                }
            default: break
        }
    }

    private static func isBitVec(_ name: String, width: Int, declared: [String: SMTSort]) -> Bool {
        guard width >= 16, width <= 64, case .bitVec(let w) = declared[name] else { return false }
        return w == width
    }

    private static func sameBitVecSort(_ a: String, _ b: String, declared: [String: SMTSort]) -> Bool {
        guard case .bitVec(let wa) = declared[a], case .bitVec(let wb) = declared[b] else { return false }
        return wa == wb && wa >= 16 && wa <= 64
    }

    // swiftlint:disable:next cyclomatic_complexity
    private static func applySoundConstBound(
        op: String,
        name: String,
        bits: [Bool],
        reversed: Bool,
        bounds: inout [String: SoundVarBound]
    ) {
        let w = bits.count
        let u = bvToUInt64(bits)
        let s = signedValue(u, width: w)
        let normOp = reversed ? flipRelOp(op) : op
        var b = bounds[name] ?? SoundVarBound()
        switch normOp {
            case "=":
                if s >= 0 { b.nonNegative = true }
                b.maxUnsigned = min(b.maxUnsigned ?? u, u)
            case "bvsge": if s >= 0 { b.nonNegative = true }
            case "bvsgt": if s >= -1 { b.nonNegative = true }
            case "bvsle":
                if s >= 0 { b.maxUnsigned = min(b.maxUnsigned ?? UInt64(s), UInt64(s)) }
            case "bvslt":
                if s > 0 { b.maxUnsigned = min(b.maxUnsigned ?? UInt64(s - 1), UInt64(s - 1)) }
            case "bvule":
                if s >= 0 {
                    b.nonNegative = true
                    b.maxUnsigned = min(b.maxUnsigned ?? u, u)
                }
            case "bvult":
                if u > 0, signedValue(u - 1, width: w) >= 0 {
                    b.nonNegative = true
                    b.maxUnsigned = min(b.maxUnsigned ?? (u - 1), u - 1)
                }
            default: return
        }
        bounds[name] = b
    }

    private static func flipRelOp(_ op: String) -> String {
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

    // swiftlint:disable:next cyclomatic_complexity
    private static func propagateSoundBounds(edges: [BoundEdge], bounds: inout [String: SoundVarBound]) {
        guard !edges.isEmpty else { return }
        for _ in 0 ..< 8 {
            var changed = false
            for edge in edges {
                var lo = bounds[edge.loVar] ?? SoundVarBound()
                var hi = bounds[edge.hiVar] ?? SoundVarBound()
                switch edge.kind {
                    case .eq:
                        if lo.nonNegative && !hi.nonNegative {
                            hi.nonNegative = true
                            changed = true
                        }
                        if hi.nonNegative && !lo.nonNegative {
                            lo.nonNegative = true
                            changed = true
                        }
                        if lo.nonNegative, let lm = lo.maxUnsigned, hi.maxUnsigned == nil || lm < hi.maxUnsigned! {
                            hi.maxUnsigned = lm
                            changed = true
                        }
                        if hi.nonNegative, let hm = hi.maxUnsigned, lo.maxUnsigned == nil || hm < lo.maxUnsigned! {
                            lo.maxUnsigned = hm
                            changed = true
                        }
                    case .ule:
                        if hi.nonNegative, let hm = hi.maxUnsigned {
                            if !lo.nonNegative {
                                lo.nonNegative = true
                                changed = true
                            }
                            if lo.maxUnsigned == nil || hm < lo.maxUnsigned! {
                                lo.maxUnsigned = hm
                                changed = true
                            }
                        }
                    case .sle:
                        if lo.nonNegative && !hi.nonNegative {
                            hi.nonNegative = true
                            changed = true
                        }
                        if lo.nonNegative, let hm = hi.maxUnsigned, lo.maxUnsigned == nil || hm < lo.maxUnsigned! {
                            lo.maxUnsigned = hm
                            changed = true
                        }
                }
                bounds[edge.loVar] = lo
                bounds[edge.hiVar] = hi
            }
            if !changed { break }
        }
    }

    private static func signedValue(_ u: UInt64, width: Int) -> Int64 {
        guard width > 0, width < 64 else { return Int64(bitPattern: u) }
        let sh = 64 - width
        return Int64(bitPattern: u << sh) >> sh
    }
}
