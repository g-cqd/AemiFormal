internal import FormalKernels
internal import TLACore

extension TLCChecker {
    struct PORActionFootprint {
        let body: Int
        let reads: Set<String>
        let writes: Set<String>
    }

    static func ampleSuccessors(
        from state: TLAState,
        footprints: [PORActionFootprint],
        independentMask: [Bool],
        visited: FingerprintSet,
        evaluator: inout TLAEvaluator
    ) throws(TLAError) -> ([TLAState], Bool) {
        if footprints.count > 1 {
            for (idx, fp) in footprints.enumerated() where independentMask[idx] {
                let succs = try evaluator.nextStates(from: state, action: fp.body)
                if !succs.isEmpty {
                    // C3 cycle proviso (F18): EVERY successor in the ample set must leave `visited`
                    // (strictly no edge back into already-explored states, preventing cycle deferral).
                    let allLeaveVisited = succs.allSatisfy { !visited.contains($0.fingerprint128) }
                    if allLeaveVisited {
                        return (succs, true)
                    }
                }
            }
        }
        var all: [TLAState] = []
        for fp in footprints {
            let succs = try evaluator.nextStates(from: state, action: fp.body)
            all.append(contentsOf: succs)
        }
        return (all, false)
    }

    static func splitDisjuncts(exprID: Int, in module: TLAModule) -> [Int] {
        var stack: [Int] = [exprID]
        var leaves: [Int] = []
        var expandedDefs: Set<String> = []
        while let cur = stack.popLast() {
            switch module.exprs[cur] {
                case .binary(.or, let lhs, let rhs):
                    stack.append(rhs)
                    stack.append(lhs)
                case .ident(let name):
                    if let def = module.definitions[name], def.parameters.isEmpty, expandedDefs.insert(name).inserted {
                        stack.append(def.body)
                    } else {
                        leaves.append(cur)
                    }
                default:
                    leaves.append(cur)
            }
        }
        return leaves
    }

    static func computeFootprint(exprID: Int, in module: TLAModule) -> PORActionFootprint {
        let varSet = Set(module.variables)
        var reads: Set<String> = []
        var writes: Set<String> = []
        var stack: [Int] = [exprID]
        var expandedDefs: Set<String> = []
        while let cur = stack.popLast() {
            visitFootprintExpr(
                module.exprs[cur],
                in: module,
                varSet: varSet,
                reads: &reads,
                writes: &writes,
                stack: &stack,
                expandedDefs: &expandedDefs
            )
        }
        return PORActionFootprint(body: exprID, reads: reads, writes: writes)
    }

    // swiftlint:disable:next cyclomatic_complexity function_parameter_count
    private static func visitFootprintExpr(
        _ expr: TLAExpr,
        in module: TLAModule,
        varSet: Set<String>,
        reads: inout Set<String>,
        writes: inout Set<String>,
        stack: inout [Int],
        expandedDefs: inout Set<String>
    ) {
        switch expr {
            case .bool, .int, .string, .unchanged:
                break
            case .ident(let name):
                if varSet.contains(name) {
                    reads.insert(name)
                } else if let def = module.definitions[name], def.parameters.isEmpty,
                    expandedDefs.insert(name).inserted
                {
                    stack.append(def.body)
                }
            case .primed(let name):
                if varSet.contains(name) { writes.insert(name) }
            case .unary(_, let a), .fieldAccess(let a, _), .boxAction(let a, _):
                stack.append(a)
            case .binary(_, let l, let r), .funcSet(let l, let r), .funcApply(let l, let r),
                .letIn(_, let l, let r), .setFilter(_, let l, let r), .funcLiteral(_, let l, let r),
                .exists(_, let l, let r), .forall(_, let l, let r), .choose(_, let l, let r):
                stack.append(l)
                stack.append(r)
            case .ifThenElse(let a, let b, let c), .funcExcept(let a, let b, let c):
                stack.append(a)
                stack.append(b)
                stack.append(c)
            case .caseExpr(let arms):
                for arm in arms {
                    if let cond = arm.condition { stack.append(cond) }
                    stack.append(arm.body)
                }
            case .setLiteral(let xs), .tupleLiteral(let xs):
                stack.append(contentsOf: xs)
            case .recordLiteral(let fields):
                for field in fields { stack.append(field.expr) }
            case .call(let name, let args):
                stack.append(contentsOf: args)
                if let def = module.definitions[name], expandedDefs.insert(name).inserted {
                    stack.append(def.body)
                }
        }
    }

    static func computeInvariantReads(
        invariants: [(name: String, body: Int)],
        in module: TLAModule
    ) -> Set<String> {
        var reads: Set<String> = []
        for inv in invariants {
            reads.formUnion(computeFootprint(exprID: inv.body, in: module).reads)
        }
        return reads
    }

    static func computeIndependentMask(
        footprints: [PORActionFootprint],
        invReads: Set<String>
    ) -> [Bool] {
        var mask = Array(repeating: false, count: footprints.count)
        for i in 0 ..< footprints.count {
            let fi = footprints[i]
            guard !fi.writes.isEmpty else { continue }
            var independent = true
            for j in 0 ..< footprints.count where j != i {
                let fj = footprints[j]
                if !fi.writes.isDisjoint(with: fj.reads)
                    || !fi.writes.isDisjoint(with: fj.writes)
                    || !fj.writes.isDisjoint(with: fi.reads)
                {
                    independent = false
                    break
                }
            }
            // C2 visibility proviso (F18): an ample action must be invisible to ALL invariants
            // (writes disjoint from invariant reads). Removing the unsound `writes.count == 1` bypass.
            if independent && invReads.isDisjoint(with: fi.writes) {
                mask[i] = true
            }
        }
        return mask
    }

    static func buildPORTrace(endingAt index: Int, nodes: [TLCCheckpoint.Node]) -> [TLAState] {
        var reversed: [TLAState] = []
        var cursor: Int? = index
        while let idx = cursor {
            reversed.append(nodes[idx].state)
            cursor = nodes[idx].parent
        }
        return reversed.reversed()
    }
}
