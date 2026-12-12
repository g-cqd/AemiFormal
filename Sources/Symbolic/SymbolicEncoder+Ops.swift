internal import FormalSAT
internal import TLACore

extension SymbolicEncoder {
    static func encodeUnary(
        op: TLAExpr.UnaryOp,
        arg: EncodedValue,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) -> EncodedValue {
        switch op {
            case .not:
                guard arg.sort == .bool else { throw .typeMismatch("~ requires Bool") }
                return EncodedValue(termID: builder.not(arg.termID), sort: .bool)
            case .negate:
                guard case .signedBV = arg.sort else { throw .typeMismatch("unary - requires integer") }
                return EncodedValue(termID: builder.apply("bvneg", [arg.termID]), sort: arg.sort)
            default:
                throw .unsupportedExpression("unary operator \(op)")
        }
    }

    static func encodeBinary(
        op: TLAExpr.BinaryOp,
        lhs: EncodedValue,
        rhs: EncodedValue,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) -> EncodedValue {
        switch op {
            case .and:
                guard lhs.sort == .bool, rhs.sort == .bool else { throw .typeMismatch("/\\ requires Bool") }
                return EncodedValue(termID: builder.and([lhs.termID, rhs.termID]), sort: .bool)
            case .or:
                guard lhs.sort == .bool, rhs.sort == .bool else { throw .typeMismatch("\\/ requires Bool") }
                return EncodedValue(termID: builder.or([lhs.termID, rhs.termID]), sort: .bool)
            case .implies:
                guard lhs.sort == .bool, rhs.sort == .bool else { throw .typeMismatch("=> requires Bool") }
                return EncodedValue(termID: builder.apply("=>", [lhs.termID, rhs.termID]), sort: .bool)
            case .iff:
                guard lhs.sort == .bool, rhs.sort == .bool else { throw .typeMismatch("<=> requires Bool") }
                return EncodedValue(termID: builder.eq(lhs.termID, rhs.termID), sort: .bool)
            case .eq:
                guard lhs.sort == rhs.sort else { throw .typeMismatch("= operands must match sort") }
                return EncodedValue(termID: builder.eq(lhs.termID, rhs.termID), sort: .bool)
            case .neq:
                guard lhs.sort == rhs.sort else { throw .typeMismatch("# operands must match sort") }
                return EncodedValue(termID: builder.not(builder.eq(lhs.termID, rhs.termID)), sort: .bool)
            case .lt:
                return try bvCompare("bvslt", lhs: lhs, rhs: rhs, builder: &builder)
            case .le:
                return try bvCompare("bvsle", lhs: lhs, rhs: rhs, builder: &builder)
            case .gt:
                return try bvCompare("bvsgt", lhs: lhs, rhs: rhs, builder: &builder)
            case .ge:
                return try bvCompare("bvsge", lhs: lhs, rhs: rhs, builder: &builder)
            case .add:
                return try bvArith("bvadd", lhs: lhs, rhs: rhs, builder: &builder)
            case .sub:
                return try bvArith("bvsub", lhs: lhs, rhs: rhs, builder: &builder)
            case .mul:
                return try bvArith("bvmul", lhs: lhs, rhs: rhs, builder: &builder)
            case .div:
                return try bvArith("bvsdiv", lhs: lhs, rhs: rhs, builder: &builder)
            case .mod:
                return try bvArith("bvsrem", lhs: lhs, rhs: rhs, builder: &builder)
            default:
                throw .unsupportedExpression("binary operator \(op)")
        }
    }

    private static func bvCompare(
        _ op: String,
        lhs: EncodedValue,
        rhs: EncodedValue,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) -> EncodedValue {
        guard case .signedBV = lhs.sort, lhs.sort == rhs.sort else {
            throw .typeMismatch("\(op) requires matching integer sorts")
        }
        return EncodedValue(termID: builder.apply(op, [lhs.termID, rhs.termID]), sort: .bool)
    }

    private static func bvArith(
        _ op: String,
        lhs: EncodedValue,
        rhs: EncodedValue,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) -> EncodedValue {
        guard case .signedBV = lhs.sort, lhs.sort == rhs.sort else {
            throw .typeMismatch("\(op) requires matching integer sorts")
        }
        return EncodedValue(termID: builder.apply(op, [lhs.termID, rhs.termID]), sort: lhs.sort)
    }

    static func finishCaseExpr(
        armCount: Int,
        hasOther: Bool,
        stack: inout [EncodedValue],
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) -> EncodedValue {
        guard armCount > 0 else { throw .unsupportedExpression("empty CASE") }
        var acc: EncodedValue
        let conditionalCount: Int
        if hasOther {
            acc = stack.removeLast()
            conditionalCount = armCount - 1
        } else {
            let lastBody = stack.removeLast()
            _ = stack.removeLast()
            acc = lastBody
            conditionalCount = armCount - 1
        }
        for _ in 0 ..< conditionalCount {
            let body = stack.removeLast()
            let cond = stack.removeLast()
            guard cond.sort == .bool, body.sort == acc.sort else {
                throw .typeMismatch("CASE arm type mismatch")
            }
            acc = EncodedValue(termID: builder.ite(cond.termID, body.termID, acc.termID), sort: acc.sort)
        }
        return acc
    }

    static func finiteDomainValues(
        _ domainID: Int,
        module: TLAModule,
        config: SymbolicConfig,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) -> [EncodedValue] {
        switch module.exprs[domainID] {
            case .ident("BOOLEAN"):
                return [
                    EncodedValue(termID: builder.boolLit(false), sort: .bool),
                    EncodedValue(termID: builder.boolLit(true), sort: .bool)
                ]
            case .binary(.range, let loID, let hiID):
                guard let lo = constInt(loID, module: module, config: config),
                    let hi = constInt(hiID, module: module, config: config),
                    hi - lo <= 128
                else {
                    throw .unsupportedExpression("symbolic quantifier range must be constant with <= 128 elements")
                }
                if lo > hi { return [] }
                return (lo ... hi)
                    .map { n in
                        EncodedValue(
                            termID: builder.bvSigned(Int64(n), width: config.bitWidth),
                            sort: .signedBV(config.bitWidth)
                        )
                    }
            case .setLiteral(let elems):
                var out: [EncodedValue] = []
                for e in elems {
                    if case .bool(let b) = module.exprs[e] {
                        out.append(EncodedValue(termID: builder.boolLit(b), sort: .bool))
                    } else if let n = constInt(e, module: module, config: config) {
                        out.append(
                            EncodedValue(
                                termID: builder.bvSigned(Int64(n), width: config.bitWidth),
                                sort: .signedBV(config.bitWidth)
                            )
                        )
                    } else {
                        throw .unsupportedExpression("symbolic quantifier set must contain constant literals")
                    }
                }
                return out
            default:
                throw .unsupportedExpression("symbolic quantifier domain must be constant finite set or range")
        }
    }

    private static func constInt(_ id: Int, module: TLAModule, config: SymbolicConfig) -> Int? {
        switch module.exprs[id] {
            case .int(let n): return n
            case .ident(let name): return config.constants[name]
            default: return nil
        }
    }
}
