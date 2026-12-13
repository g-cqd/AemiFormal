internal import FormalSupport

extension SMTSolver {
    static func evalOp(
        _ op: String,
        indices: [Int],
        args: [BitValue],
        blaster: inout BitBlaster,
        theory: inout TheoryContext,
        budget: inout Budget
    ) throws(SATError) -> BitValue {
        switch op {
            case "not", "and", "or", "=>", "xor", "=", "distinct", "ite":
                return try evalCoreOp(op, args: args, blaster: &blaster, theory: &theory, budget: &budget)
            case "select", "store", "const_array":
                return try evalArrayOp(
                    op,
                    indices: indices,
                    args: args,
                    blaster: &blaster,
                    theory: &theory,
                    budget: &budget
                )
            case "extract", "zero_extend", "sign_extend", "concat", "bvnot", "bvneg":
                return try evalBVStructural(op, indices: indices, args: args, blaster: &blaster, budget: &budget)
            case "bvand", "bvor", "bvxor", "bvadd", "bvsub", "bvmul", "bvshl", "bvlshr", "bvashr":
                return try evalBVBinary(op, args: args, blaster: &blaster, budget: &budget)
            case "bvudiv", "bvurem", "bvsdiv", "bvsrem":
                return try evalBVDiv(op, args: args, blaster: &blaster, budget: &budget)
            case "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge":
                return try evalBVCompare(op, args: args, blaster: &blaster, budget: &budget)
            default:
                if theory.ufDecls[op] != nil {
                    var scalars: [ScalarValue] = []
                    scalars.reserveCapacity(args.count)
                    for a in args {
                        guard let s = a.asScalar else { throw .typeError("array argument to UF `\(op)` not supported") }
                        scalars.append(s)
                    }
                    return try theory.applyUF(name: op, args: scalars, blaster: &blaster, budget: &budget).asBitValue
                }
                throw .unsupportedOperator("SMT operator `\(op)`")
        }
    }

    private static func evalArrayOp(
        _ op: String,
        indices: [Int],
        args: [BitValue],
        blaster: inout BitBlaster,
        theory: inout TheoryContext,
        budget: inout Budget
    ) throws(SATError) -> BitValue {
        if op == "const_array" {
            guard indices.count == 2, args.count == 1, let defVal = args[0].asScalar else {
                throw .typeError("`as const` requires a scalar default value")
            }
            let idxSort: SMTSort.ScalarSort = indices[0] == 0 ? .bool : .bitVec(indices[0])
            let elemSort: SMTSort.ScalarSort = indices[1] == 0 ? .bool : .bitVec(indices[1])
            return .array(theory.constArray(index: idxSort, element: elemSort, defaultValue: defVal))
        }
        if op == "select" {
            guard args.count == 2, case .array(let arr) = args[0], let idx = args[1].asScalar else {
                throw .typeError("`select` requires (Array, Scalar)")
            }
            return try theory.select(arr, at: idx, blaster: &blaster, budget: &budget).asBitValue
        }
        guard args.count == 3, case .array(let arr) = args[0],
            let idx = args[1].asScalar, let val = args[2].asScalar
        else {
            throw .typeError("`store` requires (Array, Scalar, Scalar)")
        }
        return .array(try theory.store(arr, at: idx, value: val))
    }

    private static func evalCoreOp(
        _ op: String,
        args: [BitValue],
        blaster: inout BitBlaster,
        theory: inout TheoryContext,
        budget: inout Budget
    ) throws(SATError) -> BitValue {
        switch op {
            case "not":
                return .bool(blaster.aig.not(try expectBool(args, at: 0, op: op)))
            case "and":
                let lits = try args.indices.map { i throws(SATError) in try expectBool(args, at: i, op: op) }
                return .bool(try blaster.aig.andAll(lits, budget: &budget))
            case "or":
                let lits = try args.indices.map { i throws(SATError) in try expectBool(args, at: i, op: op) }
                return .bool(try blaster.aig.orAll(lits, budget: &budget))
            case "=>":
                guard args.count >= 2 else { throw .typeError("`=>` requires at least 2 arguments") }
                var acc = try expectBool(args, at: args.count - 1, op: op)
                for i in stride(from: args.count - 2, through: 0, by: -1) {
                    acc = try blaster.aig.implies(try expectBool(args, at: i, op: op), acc, budget: &budget)
                }
                return .bool(acc)
            case "xor":
                guard args.count >= 2 else { throw .typeError("`xor` requires at least 2 arguments") }
                var acc = try expectBool(args, at: 0, op: op)
                for i in 1 ..< args.count {
                    acc = try blaster.aig.xor(acc, try expectBool(args, at: i, op: op), budget: &budget)
                }
                return .bool(acc)
            case "=":
                return .bool(try evalEqual(args, blaster: &blaster, theory: &theory, budget: &budget))
            case "distinct":
                return .bool(blaster.aig.not(try evalEqual(args, blaster: &blaster, theory: &theory, budget: &budget)))
            case "ite":
                return try evalIte(args, blaster: &blaster, theory: &theory, budget: &budget)
            default:
                throw .unsupportedOperator(op)
        }
    }

    private static func evalIte(
        _ args: [BitValue],
        blaster: inout BitBlaster,
        theory: inout TheoryContext,
        budget: inout Budget
    ) throws(SATError) -> BitValue {
        guard args.count == 3 else { throw .typeError("`ite` requires 3 arguments") }
        let c = try expectBool(args, at: 0, op: "ite")
        switch (args[1], args[2]) {
            case (.bool(let t), .bool(let e)):
                return .bool(try blaster.aig.ite(c, t, e, budget: &budget))
            case (.bv(let t), .bv(let e)):
                return .bv(try blaster.bvIte(c, t, e, budget: &budget))
            case (.array(let t), .array(let e)):
                return .array(try theory.arrayIte(c, t, e, blaster: &blaster, budget: &budget))
            default:
                throw .typeError("`ite` branch sort mismatch")
        }
    }

    private static func evalEqual(
        _ args: [BitValue],
        blaster: inout BitBlaster,
        theory: inout TheoryContext,
        budget: inout Budget
    ) throws(SATError) -> SATLiteral {
        guard args.count == 2 else { throw .typeError("`=` requires 2 arguments") }
        switch (args[0], args[1]) {
            case (.bool(let a), .bool(let b)):
                return try blaster.aig.iff(a, b, budget: &budget)
            case (.bv(let a), .bv(let b)):
                return try blaster.bvEq(a, b, budget: &budget)
            case (.array(let a), .array(let b)):
                return try theory.arrayEq(a, b, blaster: &blaster, budget: &budget)
            default:
                throw .typeError("`=` operand sort mismatch")
        }
    }

    private static func evalBVStructural(
        _ op: String,
        indices: [Int],
        args: [BitValue],
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) -> BitValue {
        switch op {
            case "extract":
                guard indices.count == 2 else { throw .typeError("`extract` requires 2 indices") }
                return .bv(try blaster.extract(try expectBV(args, at: 0, op: op), high: indices[0], low: indices[1]))
            case "zero_extend":
                guard indices.count == 1 else { throw .typeError("`zero_extend` requires 1 index") }
                return .bv(blaster.zeroExtend(try expectBV(args, at: 0, op: op), by: indices[0]))
            case "sign_extend":
                guard indices.count == 1 else { throw .typeError("`sign_extend` requires 1 index") }
                return .bv(blaster.signExtend(try expectBV(args, at: 0, op: op), by: indices[0]))
            case "concat":
                return .bv(blaster.concat(try expectBV(args, at: 0, op: op), try expectBV(args, at: 1, op: op)))
            case "bvnot":
                return .bv(blaster.bvnot(try expectBV(args, at: 0, op: op)))
            case "bvneg":
                return .bv(try blaster.bvneg(try expectBV(args, at: 0, op: op), budget: &budget))
            default:
                throw .unsupportedOperator(op)
        }
    }

    private static func evalBVBinary(
        _ op: String,
        args: [BitValue],
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) -> BitValue {
        let a = try expectBV(args, at: 0, op: op)
        let b = try expectBV(args, at: 1, op: op)
        switch op {
            case "bvand": return .bv(try blaster.bvand(a, b, budget: &budget))
            case "bvor": return .bv(try blaster.bvor(a, b, budget: &budget))
            case "bvxor": return .bv(try blaster.bvxor(a, b, budget: &budget))
            case "bvadd": return .bv(try blaster.bvadd(a, b, budget: &budget))
            case "bvsub": return .bv(try blaster.bvsub(a, b, budget: &budget))
            case "bvmul": return .bv(try blaster.bvmul(a, b, budget: &budget))
            case "bvshl": return .bv(try blaster.bvshl(a, b, budget: &budget))
            case "bvlshr": return .bv(try blaster.bvlshr(a, b, budget: &budget))
            case "bvashr": return .bv(try blaster.bvashr(a, b, budget: &budget))
            default: throw .unsupportedOperator(op)
        }
    }

    private static func evalBVDiv(
        _ op: String,
        args: [BitValue],
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) -> BitValue {
        let a = try expectBV(args, at: 0, op: op)
        let b = try expectBV(args, at: 1, op: op)
        switch op {
            case "bvudiv": return .bv(try blaster.bvudiv(a, b, budget: &budget))
            case "bvurem": return .bv(try blaster.bvurem(a, b, budget: &budget))
            case "bvsdiv": return .bv(try blaster.bvsdiv(a, b, budget: &budget))
            case "bvsrem": return .bv(try blaster.bvsrem(a, b, budget: &budget))
            default: throw .unsupportedOperator(op)
        }
    }

    private static func evalBVCompare(
        _ op: String,
        args: [BitValue],
        blaster: inout BitBlaster,
        budget: inout Budget
    ) throws(SATError) -> BitValue {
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

    private static func expectBool(_ args: [BitValue], at idx: Int, op: String) throws(SATError) -> SATLiteral {
        guard idx < args.count, case .bool(let l) = args[idx] else {
            throw .typeError("`\(op)` expected Bool argument at index \(idx)")
        }
        return l
    }

    private static func expectBV(_ args: [BitValue], at idx: Int, op: String) throws(SATError) -> [SATLiteral] {
        guard idx < args.count, case .bv(let bits) = args[idx] else {
            throw .typeError("`\(op)` expected BitVec argument at index \(idx)")
        }
        return bits
    }
}
