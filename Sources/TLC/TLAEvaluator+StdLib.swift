internal import FormalSupport
internal import TLACore

extension TLAEvaluator {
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
            case ("IsFiniteSet", 1):
                if case .set = args[0] { return .bool(true) }
                if case .funcSet = args[0] { return .bool(true) }
                throw .evalError("IsFiniteSet expects a set")
            case ("Cardinality", 1):
                guard case .set(let elems) = args[0] else { throw .evalError("Cardinality expects a finite set") }
                return .int(elems.count)
            case ("ToString", 1):
                return .string("\(args[0])")
            case ("Assert", 2):
                guard case .bool(let ok) = args[0] else { throw .evalError("Assert expects Bool as first argument") }
                if !ok { throw .evalError("TLC Assert failed: \(args[1])") }
                return .bool(true)
            case ("Permutations", 1):
                guard case .set(let elems) = args[0] else { throw .evalError("Permutations expects a finite set") }
                return try buildPermutations(elems)
            default:
                return try applyBagsBuiltin(name: name, args: args)
        }
    }

    /// Iterative Heap's algorithm generating all bijections `[e \in S |-> ...]` (ADR-0003: zero recursion).
    private func buildPermutations(_ elems: [TLAValue]) throws(TLAError) -> TLAValue {
        let n = elems.count
        guard n <= 8 else { throw .evalError("Permutations set size \(n) exceeds cap (8)") }
        if n == 0 { return .makeSet([.makeFunction([])]) }
        var perm = elems
        var c = [Int](repeating: 0, count: n)
        var out: [TLAValue] = [.makeFunction(Array(zip(elems, perm)))]
        var i = 0
        while i < n {
            if c[i] < i {
                if (i & 1) == 0 { perm.swapAt(0, i) } else { perm.swapAt(c[i], i) }
                out.append(.makeFunction(Array(zip(elems, perm))))
                c[i] += 1
                i = 0
            } else {
                c[i] = 0
                i += 1
            }
        }
        return .makeSet(out)
    }

    private func applyBagsBuiltin(name: String, args: [TLAValue]) throws(TLAError) -> TLAValue? {
        switch (name, args.count) {
            case ("IsABag", 1):
                guard case .function(let entries) = args[0] else { return .bool(false) }
                return .bool(entries.allSatisfy { if case .int(let n) = $0.value { n > 0 } else { false } })
            case ("BagToSet", 1):
                guard case .function(let entries) = args[0] else { throw .evalError("BagToSet expects a bag") }
                return .makeSet(entries.map(\.key))
            case ("SetToBag", 1):
                guard case .set(let elems) = args[0] else { throw .evalError("SetToBag expects a set") }
                return .makeFunction(elems.map { ($0, .int(1)) })
            case ("BagCardinality", 1):
                guard case .function(let entries) = args[0] else { throw .evalError("BagCardinality expects a bag") }
                var total = 0
                for entry in entries {
                    guard case .int(let n) = entry.value, n > 0 else { throw .evalError("invalid bag multiplicity") }
                    let (sum, ov) = total.addingReportingOverflow(n)
                    if ov { throw .evalError("BagCardinality overflow") }
                    total = sum
                }
                return .int(total)
            case ("BagIn", 2):
                guard case .function(let entries) = args[1] else { throw .evalError("BagIn expects (elem, bag)") }
                return .bool(entries.contains { $0.key == args[0] })
            case ("CopiesIn", 2):
                guard case .function(let entries) = args[1] else { throw .evalError("CopiesIn expects (elem, bag)") }
                if let hit = entries.first(where: { $0.key == args[0] }), case .int(let n) = hit.value {
                    return .int(n)
                }
                return .int(0)
            default:
                return nil
        }
    }
}
