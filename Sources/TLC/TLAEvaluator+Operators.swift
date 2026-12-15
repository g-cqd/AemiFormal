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

    func applyFuncLookup(base: TLAValue, key: TLAValue) throws(TLAError) -> TLAValue {
        switch base {
            case .function(let entries):
                guard let idx = binarySearchFunction(entries, key: key) else {
                    throw .evalError("key `\(key)` not in function domain")
                }
                return entries[idx].value
            case .record(let fields):
                guard case .string(let name) = key, let idx = binarySearchRecord(fields, key: name) else {
                    throw .evalError("field `\(key)` not in record")
                }
                return fields[idx].value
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
                guard let idx = binarySearchFunction(entries, key: key) else {
                    throw .evalError("EXCEPT key `\(key)` not in function domain")
                }
                var updated = entries
                updated[idx] = TLAValue.Entry(key: key, value: value)
                return .function(updated)
            case .record(let fields):
                guard case .string(let name) = key, let idx = binarySearchRecord(fields, key: name) else {
                    throw .evalError("EXCEPT field `\(key)` not in record")
                }
                var updated = fields
                updated[idx] = TLAValue.Field(key: name, value: value)
                return .record(updated)
            case .tuple(let elems):
                guard case .int(let idx) = key, idx >= 1, idx <= elems.count else {
                    throw .evalError("EXCEPT index `\(key)` out of bounds 1..\(elems.count)")
                }
                var updated = elems
                updated[idx - 1] = value
                return .tuple(updated)
            default:
                throw .evalError("EXCEPT requires a function or record")
        }
    }

    private func binarySearchFunction(_ entries: [TLAValue.Entry], key: TLAValue) -> Int? {
        var lo = 0
        var hi = entries.count - 1
        while lo <= hi {
            let mid = lo + ((hi - lo) >> 1)
            let cmp = TLAValue.compare(entries[mid].key, key)
            if cmp == 0 { return mid }
            if cmp < 0 { lo = mid + 1 } else { hi = mid - 1 }
        }
        return nil
    }

    private func binarySearchRecord(_ fields: [TLAValue.Field], key: String) -> Int? {
        var lo = 0
        var hi = fields.count - 1
        while lo <= hi {
            let mid = lo + ((hi - lo) >> 1)
            if fields[mid].key == key { return mid }
            if fields[mid].key < key { lo = mid + 1 } else { hi = mid - 1 }
        }
        return nil
    }

    mutating func applyBinary(_ op: TLAExpr.BinaryOp, _ lhs: TLAValue, _ rhs: TLAValue) throws(TLAError) -> TLAValue {
        switch op {
            case .eq:
                try ensureComparable(lhs, rhs)
                return .bool(lhs == rhs)
            case .neq:
                try ensureComparable(lhs, rhs)
                return .bool(lhs != rhs)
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
                let domSet = Set(domain)
                let codSet = Set(codomain)
                switch elem {
                    case .function(let entries):
                        guard entries.count == domSet.count else { return false }
                        return entries.allSatisfy { domSet.contains($0.key) && codSet.contains($0.value) }
                    case .tuple(let elems):
                        guard elems.count == domSet.count else { return false }
                        for (i, v) in elems.enumerated() where !domSet.contains(.int(i + 1)) || !codSet.contains(v) {
                            return false
                        }
                        return true
                    case .record(let fields):
                        guard fields.count == domSet.count else { return false }
                        return fields.allSatisfy { domSet.contains(.string($0.key)) && codSet.contains($0.value) }
                    default:
                        return false
                }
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
                let q = a / b
                let r = a % b
                return .int(r != 0 && ((a < 0) != (b < 0)) ? q - 1 : q)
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

    private func ensureComparable(_ lhs: TLAValue, _ rhs: TLAValue) throws(TLAError) {
        switch (lhs, rhs) {
            case (.bool, .bool), (.int, .int), (.string, .string),
                (.set, .set), (.set, .funcSet), (.funcSet, .set), (.funcSet, .funcSet),
                (.tuple, .tuple), (.record, .record), (.function, .function),
                (.tuple, .function), (.function, .tuple), (.record, .function), (.function, .record):
                return
            default:
                throw .evalError("cannot compare incompatible TLA+ value types `\(lhs)` and `\(rhs)`")
        }
    }
}
