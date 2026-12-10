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
            case (.domain, .function(let entries)):
                return .makeSet(entries.map(\.key))
            case (.domain, .record(let fields)):
                return .makeSet(fields.map { .string($0.key) })
            case (.domain, .tuple(let elems)):
                return .set(elems.isEmpty ? [] : (1 ... elems.count).map { .int($0) })
            case (.bigUnion, .set(let sets)):
                var merged: [TLAValue] = []
                for elem in sets {
                    guard case .set(let inner) = elem else { throw .evalError("UNION requires a set of sets") }
                    merged.append(contentsOf: inner)
                }
                return .makeSet(merged)
            case (.subset, .set(let elems)):
                guard elems.count <= 16 else { throw .evalError("SUBSET domain too large (\(elems.count))") }
                var subsets: [TLAValue] = [.set([])]
                for elem in elems {
                    let count = subsets.count
                    for idx in 0 ..< count {
                        if case .set(let existing) = subsets[idx] {
                            subsets.append(.makeSet(existing + [elem]))
                        }
                    }
                }
                return .makeSet(subsets)
            default:
                throw .evalError("type error in unary operator")
        }
    }

    func applySequenceBuiltin(name: String, args: [TLAValue]) throws(TLAError) -> TLAValue? {
        switch (name, args.count) {
            case ("Len", 1):
                guard case .tuple(let elems) = args[0] else { throw .evalError("Len expects a sequence") }
                return .int(elems.count)
            case ("Head", 1):
                guard case .tuple(let elems) = args[0], let first = elems.first else {
                    throw .evalError("Head expects a non-empty sequence")
                }
                return first
            case ("Tail", 1):
                guard case .tuple(let elems) = args[0], !elems.isEmpty else {
                    throw .evalError("Tail expects a non-empty sequence")
                }
                return .tuple(Array(elems.dropFirst()))
            case ("Append", 2):
                guard case .tuple(let elems) = args[0] else { throw .evalError("Append expects a sequence") }
                return .tuple(elems + [args[1]])
            case ("SubSeq", 3):
                guard case .tuple(let elems) = args[0],
                    case .int(let m) = args[1],
                    case .int(let n) = args[2]
                else { throw .evalError("SubSeq expects (seq, Int, Int)") }
                if m > n { return .tuple([]) }
                guard m >= 1, n <= elems.count else { throw .evalError("SubSeq bounds \(m)..\(n) out of range") }
                return .tuple(Array(elems[(m - 1) ..< n]))
            default:
                return nil
        }
    }

    func applyFuncLookup(base: TLAValue, key: TLAValue) throws(TLAError) -> TLAValue {
        switch base {
            case .function(let entries):
                guard let hit = entries.first(where: { $0.key == key }) else {
                    throw .evalError("key `\(key)` not in function domain")
                }
                return hit.value
            case .record(let fields):
                guard case .string(let name) = key, let hit = fields.first(where: { $0.key == name }) else {
                    throw .evalError("field `\(key)` not in record")
                }
                return hit.value
            case .tuple(let elems):
                guard case .int(let idx) = key, idx >= 1, idx <= elems.count else {
                    throw .evalError("tuple index `\(key)` out of bounds 1..\(elems.count)")
                }
                return elems[idx - 1]
            default:
                throw .evalError("cannot apply `\(base)` as a function")
        }
    }

    func applyFuncExcept(base: TLAValue, key: TLAValue, value: TLAValue) throws(TLAError) -> TLAValue {
        switch base {
            case .function(let entries):
                var pairs = entries.map { ($0.key, $0.value) }
                guard let idx = pairs.firstIndex(where: { $0.0 == key }) else {
                    throw .evalError("EXCEPT key `\(key)` not in function domain")
                }
                pairs[idx] = (key, value)
                return .makeFunction(pairs)
            case .record(let fields):
                guard case .string(let name) = key else { throw .evalError("record EXCEPT requires string key") }
                var pairs = fields.map { ($0.key, $0.value) }
                guard let idx = pairs.firstIndex(where: { $0.0 == name }) else {
                    throw .evalError("EXCEPT field `\(name)` not in record")
                }
                pairs[idx] = (name, value)
                return .makeRecord(pairs)
            default:
                throw .evalError("EXCEPT requires a function or record")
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
                return .bool(try isMember(lhs, of: rhs))
            case .notMem:
                return .bool(try !isMember(lhs, of: rhs))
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
            case .concat:
                guard case .tuple(let a) = lhs, case .tuple(let b) = rhs else {
                    throw .evalError("`\\o` expects sequences")
                }
                return .tuple(a + b)
            default:
                throw .evalError("unexpected binary operator")
        }
    }

    private func isMember(_ elem: TLAValue, of setVal: TLAValue) throws(TLAError) -> Bool {
        switch setVal {
            case .set(let elems):
                return elems.contains(elem)
            case .funcSet(let domain, let codomain):
                guard case .function(let entries) = elem else { return false }
                let domSet = Set(domain)
                let codSet = Set(codomain)
                guard entries.count == domSet.count else { return false }
                return entries.allSatisfy { domSet.contains($0.key) && codSet.contains($0.value) }
            default:
                throw .evalError("`\\in` expects a set or function space on RHS")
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
