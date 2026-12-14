internal import FormalSupport

extension SMTSolver {
    static func evalBVExtend(
        op: String,
        signed: Bool,
        indices: [Int],
        bits: [SATLiteral],
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) -> BitValue {
        guard indices.count == 1, indices[0] >= 0 else {
            throw .typeError("`\(op)` requires 1 non-negative index")
        }
        let extra = indices[0]
        guard extra <= SMTLibParser.maxBitVecWidth - bits.count else {
            throw .typeError("`\(op)` result width exceeds limit")
        }
        do { try budget.checkNodes(bits.count + extra, operation: "SMTSolver.\(op)") } catch { throw .limit(error) }
        return .bv(signed ? blaster.signExtend(bits, by: extra) : blaster.zeroExtend(bits, by: extra))
    }

    static func evalBVConcat(
        args: [BitValue],
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) -> BitValue {
        guard !args.isEmpty else { throw .typeError("`concat` requires at least 1 argument") }
        var acc = try expectBV(args, at: 0, op: "concat")
        for i in 1 ..< args.count {
            let next = try expectBV(args, at: i, op: "concat")
            guard next.count <= SMTLibParser.maxBitVecWidth - acc.count else {
                throw .typeError("`concat` result width exceeds limit")
            }
            let total = acc.count + next.count
            do { try budget.checkNodes(total, operation: "SMTSolver.concat") } catch { throw .limit(error) }
            acc = blaster.concat(acc, next)
        }
        return .bv(acc)
    }

    static func evalBVFold(
        op: String,
        args: [BitValue],
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) -> BitValue {
        guard !args.isEmpty else { throw .typeError("`\(op)` requires at least 1 argument") }
        var acc = try expectBV(args, at: 0, op: op)
        for i in 1 ..< args.count {
            let rhs = try expectBV(args, at: i, op: op)
            switch op {
                case "bvand": acc = try blaster.bvand(acc, rhs, budget: &budget)
                case "bvor": acc = try blaster.bvor(acc, rhs, budget: &budget)
                case "bvxor": acc = try blaster.bvxor(acc, rhs, budget: &budget)
                case "bvadd": acc = try blaster.bvadd(acc, rhs, budget: &budget)
                case "bvmul": acc = try blaster.bvmul(acc, rhs, budget: &budget)
                default: throw .unsupportedOperator(op)
            }
        }
        return .bv(acc)
    }

    static func evalBVBinary(
        _ op: String,
        args: [BitValue],
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) -> BitValue {
        guard args.count == 2 else { throw .typeError("`\(op)` requires 2 arguments") }
        let a = try expectBV(args, at: 0, op: op)
        let b = try expectBV(args, at: 1, op: op)
        switch op {
            case "bvsub": return .bv(try blaster.bvsub(a, b, budget: &budget))
            case "bvshl": return .bv(try blaster.bvshl(a, b, budget: &budget))
            case "bvlshr": return .bv(try blaster.bvlshr(a, b, budget: &budget))
            case "bvashr": return .bv(try blaster.bvashr(a, b, budget: &budget))
            case "bvudiv": return .bv(try blaster.bvudiv(a, b, budget: &budget))
            case "bvurem": return .bv(try blaster.bvurem(a, b, budget: &budget))
            case "bvsdiv": return .bv(try blaster.bvsdiv(a, b, budget: &budget))
            case "bvsrem": return .bv(try blaster.bvsrem(a, b, budget: &budget))
            default: throw .unsupportedOperator(op)
        }
    }

    static func evalBVCompare(
        _ op: String,
        args: [BitValue],
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) -> BitValue {
        guard args.count == 2 else { throw .typeError("`\(op)` requires 2 arguments") }
        let a = try expectBV(args, at: 0, op: op)
        let b = try expectBV(args, at: 1, op: op)
        switch op {
            case "bvult": return .bool(try blaster.bvult(a, b, budget: &budget))
            case "bvule": return .bool(try blaster.bvule(a, b, budget: &budget))
            case "bvugt": return .bool(try blaster.bvult(b, a, budget: &budget))
            case "bvuge": return .bool(try blaster.bvule(b, a, budget: &budget))
            case "bvslt": return .bool(try blaster.bvslt(a, b, budget: &budget))
            case "bvsle": return .bool(try blaster.bvsle(a, b, budget: &budget))
            case "bvsgt": return .bool(try blaster.bvslt(b, a, budget: &budget))
            case "bvsge": return .bool(try blaster.bvsle(b, a, budget: &budget))
            default: throw .unsupportedOperator(op)
        }
    }
}
