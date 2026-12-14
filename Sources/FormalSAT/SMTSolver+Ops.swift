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
            case "bvand", "bvor", "bvxor", "bvadd", "bvmul":
                return try evalBVFold(op: op, args: args, blaster: &blaster, budget: &budget)
            case "bvsub", "bvshl", "bvlshr", "bvashr", "bvudiv", "bvurem", "bvsdiv", "bvsrem":
                return try evalBVBinary(op, args: args, blaster: &blaster, budget: &budget)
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
        return .array(theory.store(arr, at: idx, value: val))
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
                guard args.count == 1 else { throw .typeError("`not` requires 1 argument") }
                return .bool(blaster.aig.not(try expectBool(args, at: 0, op: op)))
            case "and":
                guard !args.isEmpty else { throw .typeError("`and` requires at least 1 argument") }
                let lits = try args.indices.map { i throws(SATError) in try expectBool(args, at: i, op: op) }
                return .bool(lits.count == 1 ? lits[0] : try blaster.aig.andAll(lits, budget: &budget))
            case "or":
                guard !args.isEmpty else { throw .typeError("`or` requires at least 1 argument") }
                let lits = try args.indices.map { i throws(SATError) in try expectBool(args, at: i, op: op) }
                return .bool(lits.count == 1 ? lits[0] : try blaster.aig.orAll(lits, budget: &budget))
            case "=>":
                guard args.count >= 2 else { throw .typeError("`=>` requires at least 2 arguments") }
                var acc = try expectBool(args, at: args.count - 1, op: op)
                for i in stride(from: args.count - 2, through: 0, by: -1) {
                    acc = try blaster.aig.implies(try expectBool(args, at: i, op: op), acc, budget: &budget)
                }
                return .bool(acc)
            case "xor":
                guard !args.isEmpty else { throw .typeError("`xor` requires at least 1 argument") }
                var acc = try expectBool(args, at: 0, op: op)
                for i in 1 ..< args.count {
                    acc = try blaster.aig.xor(acc, try expectBool(args, at: i, op: op), budget: &budget)
                }
                return .bool(acc)
            case "=":
                return .bool(try evalEqualChain(args, blaster: &blaster, theory: &theory, budget: &budget))
            case "distinct":
                return .bool(try evalDistinct(args, blaster: &blaster, theory: &theory, budget: &budget))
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

    private static func evalEqualPair(
        _ lhs: BitValue,
        _ rhs: BitValue,
        blaster: inout BitBlaster,
        theory: inout TheoryContext,
        budget: inout Budget
    ) throws(SATError) -> SATLiteral {
        switch (lhs, rhs) {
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

    private static func evalEqualChain(
        _ args: [BitValue],
        blaster: inout BitBlaster,
        theory: inout TheoryContext,
        budget: inout Budget
    ) throws(SATError) -> SATLiteral {
        guard args.count >= 2 else { throw .typeError("`=` requires at least 2 arguments") }
        if args.count == 2 {
            return try evalEqualPair(args[0], args[1], blaster: &blaster, theory: &theory, budget: &budget)
        }
        var eqs: [SATLiteral] = []
        eqs.reserveCapacity(args.count - 1)
        for i in 0 ..< args.count - 1 {
            eqs.append(try evalEqualPair(args[i], args[i + 1], blaster: &blaster, theory: &theory, budget: &budget))
        }
        return try blaster.aig.andAll(eqs, budget: &budget)
    }

    private static func evalDistinct(
        _ args: [BitValue],
        blaster: inout BitBlaster,
        theory: inout TheoryContext,
        budget: inout Budget
    ) throws(SATError) -> SATLiteral {
        guard !args.isEmpty else { throw .typeError("`distinct` requires at least 1 argument") }
        if args.count == 1 { return blaster.aig.trueLit }
        if args.count == 2 {
            return blaster.aig.not(
                try evalEqualPair(args[0], args[1], blaster: &blaster, theory: &theory, budget: &budget)
            )
        }
        var neqs: [SATLiteral] = []
        for i in 0 ..< args.count {
            for j in (i + 1) ..< args.count {
                do { try budget.consumeSteps(operation: "SMTSolver.distinct") } catch { throw .limit(error) }
                let eq = try evalEqualPair(args[i], args[j], blaster: &blaster, theory: &theory, budget: &budget)
                neqs.append(blaster.aig.not(eq))
            }
        }
        return try blaster.aig.andAll(neqs, budget: &budget)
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
                guard args.count == 1, indices.count == 2 else {
                    throw .typeError("`extract` requires 2 indices and 1 argument")
                }
                return .bv(try blaster.extract(try expectBV(args, at: 0, op: op), high: indices[0], low: indices[1]))
            case "zero_extend", "sign_extend":
                guard args.count == 1 else { throw .typeError("`\(op)` requires 1 argument") }
                let a = try expectBV(args, at: 0, op: op)
                return try evalBVExtend(
                    op: op,
                    signed: op == "sign_extend",
                    indices: indices,
                    bits: a,
                    blaster: &blaster,
                    budget: &budget
                )
            case "concat":
                return try evalBVConcat(args: args, blaster: &blaster, budget: &budget)
            case "bvnot":
                guard args.count == 1 else { throw .typeError("`bvnot` requires 1 argument") }
                return .bv(blaster.bvnot(try expectBV(args, at: 0, op: op)))
            case "bvneg":
                guard args.count == 1 else { throw .typeError("`bvneg` requires 1 argument") }
                return .bv(try blaster.bvneg(try expectBV(args, at: 0, op: op), budget: &budget))
            default:
                throw .unsupportedOperator(op)
        }
    }
}
