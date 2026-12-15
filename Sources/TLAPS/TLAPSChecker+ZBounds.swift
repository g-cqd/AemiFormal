internal import FormalSupport
internal import Symbolic
internal import TLACore

extension TLAPSChecker {
    struct ZInterval: Equatable {
        var lo: Int64?
        var hi: Int64?

        mutating func tightenLo(_ v: Int64) { lo = lo.map { max($0, v) } ?? v }
        mutating func tightenHi(_ v: Int64) { hi = hi.map { min($0, v) } ?? v }

        static func hull(_ a: ZInterval, _ b: ZInterval) -> ZInterval {
            ZInterval(
                lo: (a.lo != nil && b.lo != nil) ? min(a.lo!, b.lo!) : nil,
                hi: (a.hi != nil && b.hi != nil) ? max(a.hi!, b.hi!) : nil
            )
        }
    }

    enum VarRel {
        case le(lhs: String, rhs: String, offset: Int64)
        case eq(lhs: String, rhs: String, offset: Int64)
        case eqExpr(lhs: String, rhsExpr: Int)
    }

    /// Soundly checks whether EVERY integer variable referenced in `refs0` (step 0) and `refs1`
    /// (step 1) is provably bounded over mathematical `Z` inside `[-2^(bitWidth-3), 2^(bitWidth-3)-1]`
    /// by `premises` (closing Report #14 A `P1`/`P15`/`P16`, Report #16 §2 `A1`/`A4`, Report #17 §5 `A6`–`A9`).
    // swiftlint:disable:next function_parameter_count
    static func checkPremiseSoundnessOverZ(
        premises: [Int],
        refs0: Set<String>,
        refs1: Set<String>,
        module: TLAModule,
        sorts: [String: SymbolicSort],
        config: SymbolicConfig,
        budget: inout Budget
    ) throws(SymbolicError) -> [String: String]? {
        if let unbounded = firstUnboundedIntVariable(
            premises: premises,
            refs0: refs0,
            refs1: refs1,
            module: module,
            sorts: sorts,
            bitWidth: config.bitWidth
        ) {
            return ["_unbounded_var": "integer variable `\(unbounded)` has no finite Z-interval bound in premises"]
        }
        if try SymbolicEncoder.hasTruncatedIntegerPredicate(
            exprIDs: premises,
            module: module,
            sorts: sorts,
            config: config,
            budget: &budget
        ) {
            return [
                "_truncated_premise": "premise contains an integer predicate UNSAT in signed \(config.bitWidth)-bit"
            ]
        }
        if try premisesVacuousInBitWidth(
            premises: premises,
            refs: refs0.union(refs1),
            module: module,
            sorts: sorts,
            config: config,
            budget: &budget
        ) {
            return ["_vacuous_premises": "premises are UNSAT in signed \(config.bitWidth)-bit domain"]
        }
        return nil
    }

    // swiftlint:disable:next function_parameter_count
    static func firstUnboundedIntVariable(
        premises: [Int],
        refs0: Set<String>,
        refs1: Set<String>,
        module: TLAModule,
        sorts: [String: SymbolicSort],
        bitWidth: Int
    ) -> String? {
        var requiredKeys: [String] = []
        for v in refs0.sorted() {
            if case .signedBV = sorts[v] { requiredKeys.append(v) }
        }
        for v in refs1.sorted() {
            if case .signedBV = sorts[v] { requiredKeys.append("\(v)'") }
        }
        guard !requiredKeys.isEmpty else { return nil }
        let safeMax: Int64 = bitWidth >= 64 ? (Int64(1) << 61) : (Int64(1) << max(2, bitWidth - 2)) - 1
        let safeMin: Int64 = -safeMax - 1

        let intervals = inferZIntervalsIterative(exprIDs: premises, module: module)
        for key in requiredKeys {
            guard let iv = intervals[key], let lo = iv.lo, let hi = iv.hi,
                lo <= hi, lo >= safeMin, hi <= safeMax
            else { return key }
        }
        return nil
    }

    struct ConjunctionSummary {
        var map: [String: ZInterval]
        var rels: [VarRel]
        var branchPairs: [(Int, Int)]
        var implications: [(lhs: Int, rhs: Int)]
    }

    static func scanConjunction(exprIDs: [Int], base: [String: ZInterval], module: TLAModule) -> ConjunctionSummary {
        var map = base
        var rels: [VarRel] = []
        var branchPairs: [(Int, Int)] = []
        var implications: [(lhs: Int, rhs: Int)] = []
        var stack = exprIDs
        var expanded: Set<String> = []
        while let id = stack.popLast() {
            guard id >= 0, id < module.exprs.count else { continue }
            switch module.exprs[id] {
                case .binary(.and, let l, let r):
                    stack.append(r)
                    stack.append(l)
                case .binary(.or, let l, let r): branchPairs.append((l, r))
                case .ifThenElse(_, let t, let e): branchPairs.append((t, e))
                case .binary(.implies, let l, let r): implications.append((l, r))
                case .ident(let name):
                    if let def = module.definitions[name], def.parameters.isEmpty, expanded.insert(name).inserted {
                        stack.append(def.body)
                    }
                case .unchanged(let names):
                    for v in names { rels.append(.eq(lhs: "\(v)'", rhs: v, offset: 0)) }
                case .binary(let op, let l, let r):
                    extractAtomicBound(op: op, lhs: l, rhs: r, module: module, map: &map, rels: &rels)
                default: break
            }
        }
        propagateRelations(rels, module: module, into: &map)
        return ConjunctionSummary(map: map, rels: rels, branchPairs: branchPairs, implications: implications)
    }

    private static func inferZIntervalsIterative(exprIDs: [Int], module: TLAModule) -> [String: ZInterval] {
        let top = scanConjunction(exprIDs: exprIDs, base: [:], module: module)
        var map = top.map
        for (l, r) in top.branchPairs {
            let leftMap = scanConjunction(exprIDs: [l], base: map, module: module).map
            let rightMap = scanConjunction(exprIDs: [r], base: map, module: module).map
            mergeHull(leftMap, rightMap, into: &map)
            propagateRelations(top.rels, module: module, into: &map)
        }
        var eqZeroRHS: [String: [Int]] = [:]
        var gtZeroRHS: [String: [Int]] = [:]
        for imp in top.implications {
            if let (v, kind) = matchZeroSplitCondition(imp.lhs, module: module) {
                if kind == 0 {
                    eqZeroRHS[v, default: []].append(imp.rhs)
                } else {
                    gtZeroRHS[v, default: []].append(imp.rhs)
                }
            }
        }
        for (v, r0) in eqZeroRHS {
            guard let iv = map[v], let lo = iv.lo, lo >= 0, let rPos = gtZeroRHS[v] else { continue }
            let m0 = scanConjunction(exprIDs: r0, base: map, module: module).map
            let m1 = scanConjunction(exprIDs: rPos, base: map, module: module).map
            mergeHull(m0, m1, into: &map)
        }
        propagateRelations(top.rels, module: module, into: &map)
        return map
    }

    private static func mergeHull(
        _ a: [String: ZInterval],
        _ b: [String: ZInterval],
        into map: inout [String: ZInterval]
    ) {
        for key in Set(a.keys).intersection(b.keys) {
            if let ivA = a[key], let ivB = b[key] {
                let h = ZInterval.hull(ivA, ivB)
                if let lo = h.lo { map[key, default: ZInterval()].tightenLo(lo) }
                if let hi = h.hi { map[key, default: ZInterval()].tightenHi(hi) }
            }
        }
    }

    private static func matchZeroSplitCondition(_ id: Int, module: TLAModule) -> (String, Int)? {
        guard id >= 0, id < module.exprs.count, case .binary(let op, let l, let r) = module.exprs[id] else {
            return nil
        }
        if let v = varKey(l, module: module), let c = evalConstIntIterative(r, module: module), c == 0 {
            if op == .eq { return (v, 0) }
            if op == .gt { return (v, 1) }
        }
        return nil
    }
}
