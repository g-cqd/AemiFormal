internal import FormalSAT
internal import TLACore

extension SymbolicEncoder {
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
            let bodyOv = guardOverflow(cond.termID, body.overflow, builder: &builder)
            let accOv = guardOverflow(builder.not(cond.termID), acc.overflow, builder: &builder)
            let ov = combineOverflow(
                cond.overflow,
                combineOverflow(bodyOv, accOv, builder: &builder),
                builder: &builder
            )
            acc = EncodedValue(
                termID: builder.ite(cond.termID, body.termID, acc.termID),
                sort: acc.sort,
                overflow: ov
            )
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
                    EncodedValue(termID: builder.boolLit(false), sort: .bool, overflow: nil),
                    EncodedValue(termID: builder.boolLit(true), sort: .bool, overflow: nil)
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
                            sort: .signedBV(config.bitWidth),
                            overflow: nil
                        )
                    }
            case .setLiteral(let elems):
                var out: [EncodedValue] = []
                for e in elems {
                    if case .bool(let b) = module.exprs[e] {
                        out.append(EncodedValue(termID: builder.boolLit(b), sort: .bool, overflow: nil))
                    } else if let n = constInt(e, module: module, config: config) {
                        out.append(
                            EncodedValue(
                                termID: builder.bvSigned(Int64(n), width: config.bitWidth),
                                sort: .signedBV(config.bitWidth),
                                overflow: nil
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
