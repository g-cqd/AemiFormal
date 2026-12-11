internal import FormalKernels
internal import FormalSupport
internal import TLACore

extension TLCChecker {
    /// Evaluates a `SYMMETRY` definition (`Permutations(S)`) into an array of bijective value maps.
    static func resolveSymmetryShared(
        _ symmetryName: String?,
        in module: TLAModule,
        evaluator: inout TLAEvaluator
    ) throws(TLAError) -> [[TLAValue: TLAValue]] {
        guard let symmetryName else { return [] }
        guard let def = module.definitions[symmetryName] else {
            throw .evalError("SYMMETRY `\(symmetryName)` not found")
        }
        let val = try evaluator.eval(def.body, state: [:])
        guard case .set(let funcs) = val else {
            throw .evalError("SYMMETRY `\(symmetryName)` must evaluate to a set of permutation functions")
        }
        var perms: [[TLAValue: TLAValue]] = []
        perms.reserveCapacity(funcs.count)
        for fn in funcs {
            guard case .function(let entries) = fn else {
                throw .evalError("SYMMETRY `\(symmetryName)` element is not a function")
            }
            var map: [TLAValue: TLAValue] = [:]
            for entry in entries { map[entry.key] = entry.value }
            perms.append(map)
        }
        return perms
    }

    /// Computes the canonical symmetry-reduced fingerprint of `state` by taking the minimum
    /// fingerprint across all permutations in `symmetryPerms` (Roadmap 0019).
    static func canonicalFingerprint(
        _ state: TLAState,
        viewBody: Int?,
        symmetryPerms: [[TLAValue: TLAValue]],
        evaluator: inout TLAEvaluator
    ) throws(TLAError) -> Fingerprint128 {
        if symmetryPerms.isEmpty {
            return try stateFingerprint(state, viewBody: viewBody, evaluator: &evaluator)
        }
        var best = try stateFingerprint(state, viewBody: viewBody, evaluator: &evaluator)
        for perm in symmetryPerms {
            let permuted = applyPermutation(perm, to: state)
            let fp = try stateFingerprint(permuted, viewBody: viewBody, evaluator: &evaluator)
            if fp.lo < best.lo || (fp.lo == best.lo && fp.hi < best.hi) {
                best = fp
            }
        }
        return best
    }

    private static func applyPermutation(_ perm: [TLAValue: TLAValue], to state: TLAState) -> TLAState {
        var mapped: [String: TLAValue] = [:]
        mapped.reserveCapacity(state.values.count)
        for (k, v) in state.values {
            mapped[k] = permuteValue(v, with: perm)
        }
        return TLAState(mapped)
    }

    private enum PermFrame {
        case visit(TLAValue)
        case buildSet(Int)
        case buildTuple(Int)
        case buildRecord([String])
        case buildFunction(Int)
        case buildFuncSet(domCount: Int, codCount: Int)
    }

    /// Strictly iterative permutation rewrite over arbitrary nested ``TLAValue`` trees (ADR-0003).
    private static func permuteValue(_ root: TLAValue, with perm: [TLAValue: TLAValue]) -> TLAValue {
        var stack: [PermFrame] = [.visit(root)]
        var results: [TLAValue] = []

        while let frame = stack.popLast() {
            switch frame {
                case .visit(let v):
                    if let direct = perm[v] {
                        results.append(direct)
                        continue
                    }
                    switch v {
                        case .bool, .int, .string:
                            results.append(v)
                        case .set(let elems):
                            stack.append(.buildSet(elems.count))
                            for e in elems.reversed() { stack.append(.visit(e)) }
                        case .tuple(let elems):
                            stack.append(.buildTuple(elems.count))
                            for e in elems.reversed() { stack.append(.visit(e)) }
                        case .record(let fields):
                            stack.append(.buildRecord(fields.map(\.key)))
                            for f in fields.reversed() { stack.append(.visit(f.value)) }
                        case .function(let entries):
                            stack.append(.buildFunction(entries.count))
                            for e in entries.reversed() {
                                stack.append(.visit(e.value))
                                stack.append(.visit(e.key))
                            }
                        case .funcSet(let dom, let cod):
                            stack.append(.buildFuncSet(domCount: dom.count, codCount: cod.count))
                            for c in cod.reversed() { stack.append(.visit(c)) }
                            for d in dom.reversed() { stack.append(.visit(d)) }
                    }
                case .buildSet(let n):
                    results.append(.makeSet(popN(n, &results)))
                case .buildTuple(let n):
                    results.append(.tuple(popN(n, &results)))
                case .buildRecord(let keys):
                    let vals = popN(keys.count, &results)
                    results.append(.makeRecord(Array(zip(keys, vals))))
                case .buildFunction(let n):
                    let flat = popN(n * 2, &results)
                    var pairs: [(TLAValue, TLAValue)] = []
                    pairs.reserveCapacity(n)
                    var i = 0
                    while i + 1 < flat.count {
                        pairs.append((flat[i], flat[i + 1]))
                        i += 2
                    }
                    results.append(.makeFunction(pairs))
                case .buildFuncSet(let domCount, let codCount):
                    let cod = popN(codCount, &results)
                    let dom = popN(domCount, &results)
                    results.append(.funcSet(domain: dom, codomain: cod))
            }
        }
        return results.last ?? root
    }

    private static func popN(_ count: Int, _ stack: inout [TLAValue]) -> [TLAValue] {
        let out = Array(stack[(stack.count - count)...])
        stack.removeLast(count)
        return out
    }
}
