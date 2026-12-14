internal import FormalSupport

extension SMTSolver {
    static func evalBVExtend(
        op: String,
        signed: Bool,
        indices: [Int],
        bits: [SATLiteral],
        blaster: inout BitBlaster
    ) throws(SATError) -> BitValue {
        guard indices.count == 1, indices[0] >= 0 else {
            throw .typeError("`\(op)` requires 1 non-negative index")
        }
        guard bits.count + indices[0] <= SMTLibParser.maxBitVecWidth else {
            throw .typeError("`\(op)` result width exceeds limit")
        }
        return .bv(signed ? blaster.signExtend(bits, by: indices[0]) : blaster.zeroExtend(bits, by: indices[0]))
    }
}
