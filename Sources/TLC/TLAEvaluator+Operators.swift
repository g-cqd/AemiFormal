internal import FormalSupport
internal import TLACore

extension TLAEvaluator {
    func applyUnary(_ op: TLAExpr.UnaryOp, _ val: TLAValue) throws(TLAError) -> TLAValue {
        switch (op, val) {
            case (.not, .bool(let b)):
                return .bool(!b)
            case (.negate, .int(let n)):
                guard n != Int.min else { throw .evalError("integer negation overflow") }
                return .int(-n)
            case (.cardinality, .set(let elems)):
                return .int(elems.count)
            default:
                throw .evalError("type error in unary operator")
        }
    }

    mutating func applyBinary(_ op: TLAExpr.BinaryOp, _ lhs: TLAValue, _ rhs: TLAValue) throws(TLAError) -> TLAValue {
        switch op {
            case .eq: return .bool(lhs == rhs)
            case .neq: return .bool(lhs != rhs)
            case .iff:
                guard case .bool(let a) = lhs, case .bool(let b) = rhs else { throw .evalError("`<=>` expects Bool") }
                return .bool(a == b)
            case .lt, .le, .gt, .ge, .add, .sub, .mul, .div, .mod, .range:
                guard case .int(let a) = lhs, case .int(let b) = rhs else {
                    throw .evalError("integer operator type mismatch")
                }
                return try applyIntBinary(op, a, b)
            case .mem:
                guard case .set(let elems) = rhs else { throw .evalError("`\\in` expects set on RHS") }
                return .bool(elems.contains(lhs))
            case .notMem:
                guard case .set(let elems) = rhs else { throw .evalError("`\\notin` expects set on RHS") }
                return .bool(!elems.contains(lhs))
            case .subseteq:
                guard case .set(let a) = lhs, case .set(let b) = rhs else {
                    throw .evalError("`\\subseteq` expects sets")
                }
                let setB = Set(b)
                return .bool(a.allSatisfy { setB.contains($0) })
            case .union:
                guard case .set(let a) = lhs, case .set(let b) = rhs else { throw .evalError("`\\union` expects sets") }
                return .makeSet(a + b)
            case .intersect:
                guard case .set(let a) = lhs, case .set(let b) = rhs else {
                    throw .evalError("`\\intersect` expects sets")
                }
                let setB = Set(b)
                return .makeSet(a.filter { setB.contains($0) })
            case .setMinus:
                guard case .set(let a) = lhs, case .set(let b) = rhs else { throw .evalError("`\\` expects sets") }
                let setB = Set(b)
                return .makeSet(a.filter { !setB.contains($0) })
            default:
                throw .evalError("unexpected binary operator")
        }
    }

    private mutating func applyIntBinary(_ op: TLAExpr.BinaryOp, _ a: Int, _ b: Int) throws(TLAError) -> TLAValue {
        switch op {
            case .lt: return .bool(a < b)
            case .le: return .bool(a <= b)
            case .gt: return .bool(a > b)
            case .ge: return .bool(a >= b)
            case .add:
                let (res, overflow) = a.addingReportingOverflow(b)
                if overflow { throw .evalError("integer addition overflow") }
                return .int(res)
            case .sub:
                let (res, overflow) = a.subtractingReportingOverflow(b)
                if overflow { throw .evalError("integer subtraction overflow") }
                return .int(res)
            case .mul:
                let (res, overflow) = a.multipliedReportingOverflow(by: b)
                if overflow { throw .evalError("integer multiplication overflow") }
                return .int(res)
            case .div:
                guard b != 0, !(a == Int.min && b == -1) else { throw .evalError("integer division error") }
                return .int(a / b)
            case .mod:
                guard b > 0 else { throw .evalError("TLA+ modulo requires positive divisor") }
                let r = a % b
                return .int(r >= 0 ? r : r + b)
            case .range:
                if a > b { return .set([]) }
                let span = b - a + 1
                do { try budget.checkNodes(span, operation: "TLAEvaluator.range") } catch { throw .limit(error) }
                var elems: [TLAValue] = []
                elems.reserveCapacity(span)
                for v in a ... b { elems.append(.int(v)) }
                return .set(elems)
            default:
                throw .evalError("unexpected integer operator")
        }
    }
}
