internal import FormalSAT
internal import TLACore

extension SymbolicEncoder {
    static func fitsSignedBitWidth(_ value: Int64, width: Int) -> Bool {
        if width >= 64 { return true }
        let minVal = -(Int64(1) << (width - 1))
        let maxVal = (Int64(1) << (width - 1)) - 1
        return value >= minVal && value <= maxVal
    }

    static func encodeUnary(
        op: TLAExpr.UnaryOp,
        arg: EncodedValue,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) -> EncodedValue {
        switch op {
            case .not:
                guard arg.sort == .bool else { throw .typeMismatch("~ requires Bool") }
                return EncodedValue(termID: builder.not(arg.termID), sort: .bool, overflow: arg.overflow)
            case .negate:
                guard case .signedBV(let w) = arg.sort else { throw .typeMismatch("unary - requires integer") }
                let minVal = w >= 64 ? Int64.min : -(Int64(1) << (w - 1))
                let negOv = builder.eq(arg.termID, builder.bvSigned(minVal, width: w))
                return EncodedValue(
                    termID: builder.apply("bvneg", [arg.termID]),
                    sort: arg.sort,
                    overflow: combineOverflow(arg.overflow, negOv, builder: &builder)
                )
            default:
                throw .unsupportedExpression("unary operator \(op)")
        }
    }

    // swiftlint:disable:next cyclomatic_complexity
    static func encodeBinary(
        op: TLAExpr.BinaryOp,
        lhs: EncodedValue,
        rhs: EncodedValue,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) -> EncodedValue {
        switch op {
            case .and:
                guard lhs.sort == .bool, rhs.sort == .bool else { throw .typeMismatch("/\\ requires Bool") }
                let rhsOv = guardOverflow(lhs.termID, rhs.overflow, builder: &builder)
                return EncodedValue(
                    termID: builder.and([lhs.termID, rhs.termID]),
                    sort: .bool,
                    overflow: combineOverflow(lhs.overflow, rhsOv, builder: &builder)
                )
            case .or:
                guard lhs.sort == .bool, rhs.sort == .bool else { throw .typeMismatch("\\/ requires Bool") }
                // RT-SYM1: never suppress `lhs.overflow` or `rhs.overflow` by the disjunct's wrapped value;
                // an overflowing operand that wraps to FALSE must still trigger the overflow guard.
                let ov = combineOverflow(lhs.overflow, rhs.overflow, builder: &builder)
                return EncodedValue(termID: builder.or([lhs.termID, rhs.termID]), sort: .bool, overflow: ov)
            case .implies:
                guard lhs.sort == .bool, rhs.sort == .bool else { throw .typeMismatch("=> requires Bool") }
                let rhsOv = guardOverflow(lhs.termID, rhs.overflow, builder: &builder)
                return EncodedValue(
                    termID: builder.apply("=>", [lhs.termID, rhs.termID]),
                    sort: .bool,
                    overflow: combineOverflow(lhs.overflow, rhsOv, builder: &builder)
                )
            case .iff:
                guard lhs.sort == .bool, rhs.sort == .bool else { throw .typeMismatch("<=> requires Bool") }
                return EncodedValue(
                    termID: builder.eq(lhs.termID, rhs.termID),
                    sort: .bool,
                    overflow: combineOverflow(lhs.overflow, rhs.overflow, builder: &builder)
                )
            case .eq:
                guard lhs.sort == rhs.sort else { throw .typeMismatch("= operands must match sort") }
                return EncodedValue(
                    termID: builder.eq(lhs.termID, rhs.termID),
                    sort: .bool,
                    overflow: combineOverflow(lhs.overflow, rhs.overflow, builder: &builder)
                )
            case .neq:
                guard lhs.sort == rhs.sort else { throw .typeMismatch("# operands must match sort") }
                return EncodedValue(
                    termID: builder.not(builder.eq(lhs.termID, rhs.termID)),
                    sort: .bool,
                    overflow: combineOverflow(lhs.overflow, rhs.overflow, builder: &builder)
                )
            case .lt: return try bvCompare("bvslt", lhs: lhs, rhs: rhs, builder: &builder)
            case .le: return try bvCompare("bvsle", lhs: lhs, rhs: rhs, builder: &builder)
            case .gt: return try bvCompare("bvsgt", lhs: lhs, rhs: rhs, builder: &builder)
            case .ge: return try bvCompare("bvsge", lhs: lhs, rhs: rhs, builder: &builder)
            case .add: return try bvAddSubOverflow("bvadd", lhs: lhs, rhs: rhs, builder: &builder)
            case .sub: return try bvAddSubOverflow("bvsub", lhs: lhs, rhs: rhs, builder: &builder)
            case .mul: return try bvMulOverflow(lhs: lhs, rhs: rhs, builder: &builder)
            case .div: return try bvFloorDivMod(isMod: false, lhs: lhs, rhs: rhs, builder: &builder)
            case .mod: return try bvFloorDivMod(isMod: true, lhs: lhs, rhs: rhs, builder: &builder)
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
        return EncodedValue(
            termID: builder.apply(op, [lhs.termID, rhs.termID]),
            sort: .bool,
            overflow: combineOverflow(lhs.overflow, rhs.overflow, builder: &builder)
        )
    }

    private static func bvAddSubOverflow(
        _ op: String,
        lhs: EncodedValue,
        rhs: EncodedValue,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) -> EncodedValue {
        guard case .signedBV(let w) = lhs.sort, lhs.sort == rhs.sort else {
            throw .typeMismatch("\(op) requires matching integer sorts")
        }
        let res = builder.apply(op, [lhs.termID, rhs.termID])
        let extL = builder.apply("sign_extend", [lhs.termID], indices: [1])
        let extR = builder.apply("sign_extend", [rhs.termID], indices: [1])
        let extRes = builder.apply(op, [extL, extR])
        let extNarrow = builder.apply("sign_extend", [res], indices: [1])
        let opOv = builder.not(builder.eq(extRes, extNarrow))
        let baseOv = combineOverflow(lhs.overflow, rhs.overflow, builder: &builder)
        return EncodedValue(
            termID: res,
            sort: .signedBV(w),
            overflow: combineOverflow(baseOv, opOv, builder: &builder)
        )
    }

    private static func bvMulOverflow(
        lhs: EncodedValue,
        rhs: EncodedValue,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) -> EncodedValue {
        guard case .signedBV(let w) = lhs.sort, lhs.sort == rhs.sort else {
            throw .typeMismatch("bvmul requires matching integer sorts")
        }
        let res = builder.apply("bvmul", [lhs.termID, rhs.termID])
        let extL = builder.apply("sign_extend", [lhs.termID], indices: [w])
        let extR = builder.apply("sign_extend", [rhs.termID], indices: [w])
        let extRes = builder.apply("bvmul", [extL, extR])
        let extNarrow = builder.apply("sign_extend", [res], indices: [w])
        let opOv = builder.not(builder.eq(extRes, extNarrow))
        let baseOv = combineOverflow(lhs.overflow, rhs.overflow, builder: &builder)
        return EncodedValue(
            termID: res,
            sort: .signedBV(w),
            overflow: combineOverflow(baseOv, opOv, builder: &builder)
        )
    }

    private static func bvFloorDivMod(
        isMod: Bool,
        lhs: EncodedValue,
        rhs: EncodedValue,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) -> EncodedValue {
        guard case .signedBV(let w) = lhs.sort, lhs.sort == rhs.sort else {
            throw .typeMismatch("integer div/mod requires matching integer sorts")
        }
        let zero = builder.bvSigned(0, width: w)
        let one = builder.bvSigned(1, width: w)
        let minVal = w >= 64 ? Int64.min : -(Int64(1) << (w - 1))
        let negOne = builder.bvSigned(-1, width: w)
        let divByZero = builder.eq(rhs.termID, zero)
        let minDivNeg1 = builder.and([
            builder.eq(lhs.termID, builder.bvSigned(minVal, width: w)),
            builder.eq(rhs.termID, negOne)
        ])
        let invalidDivisor = isMod ? builder.apply("bvsle", [rhs.termID, zero]) : divByZero
        let opOv = builder.or([invalidDivisor, minDivNeg1])
        let baseOv = combineOverflow(lhs.overflow, rhs.overflow, builder: &builder)
        let ov = combineOverflow(baseOv, opOv, builder: &builder)

        let q = builder.apply("bvsdiv", [lhs.termID, rhs.termID])
        let r = builder.apply("bvsrem", [lhs.termID, rhs.termID])
        let rNonZero = builder.not(builder.eq(r, zero))
        let aNeg = builder.apply("bvslt", [lhs.termID, zero])
        let bNeg = builder.apply("bvslt", [rhs.termID, zero])
        let diffSign = builder.apply("xor", [aNeg, bNeg])
        let needAdjust = builder.and([rNonZero, diffSign])
        if isMod {
            let adjusted = builder.apply("bvadd", [r, rhs.termID])
            return EncodedValue(termID: builder.ite(needAdjust, adjusted, r), sort: .signedBV(w), overflow: ov)
        }
        let adjusted = builder.apply("bvsub", [q, one])
        return EncodedValue(termID: builder.ite(needAdjust, adjusted, q), sort: .signedBV(w), overflow: ov)
    }
}
