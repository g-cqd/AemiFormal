internal import FormalKernels
internal import FormalSupport
internal import TLACore

extension TLCChecker {
    private struct DenseExpandedItem: Sendable {
        let parentIdx: Int
        let depth: Int
        let successors: [(slots: [TLAValue], fingerprint: Fingerprint128)]
    }

    /// Parallel level-synchronous zero-dictionary dense-slot BFS across `workers` Swift tasks.
    static func runParallelCompiledBFS(
        initStates: [TLAState],
        module: TLAModule,
        constants: [String: TLAValue],
        plan: CompiledBFSPlan,
        workers: Int,
        budget: inout Budget
    ) async throws -> TLCResult {
        let varNames = plan.action.variableNames
        var vm = TLABytecodeVM(module: module, constants: constants, budget: budget)
        var visited = FingerprintSet(initialCapacity: 64)
        var nodes: [DenseNode] = []
        var frontier: [Int] = []
        var fpScratch: [UInt8] = []
        fpScratch.reserveCapacity(varNames.count * 16)

        for st in initStates {
            let slots = packDense(st, variableNames: varNames)
            let fp = TLAState.fingerprint128(slots: slots, scratch: &fpScratch)
            guard visited.insert(fp) else { continue }
            try budget.checkStates(nodes.count + 1, operation: "TLCChecker.parallelInit")
            frontier.append(nodes.count)
            nodes.append(DenseNode(slots: slots, parent: nil, depth: 0))
            if let failed = try checkDenseInvariants(plan.invariants, slots: slots, vm: &vm) {
                return TLCResult(
                    verdict: .invariantViolated(name: failed, trace: [st]),
                    distinctStates: nodes.count,
                    transitionsChecked: 0,
                    diameter: 0
                )
            }
        }

        var transitions = 0
        var diameter = 0
        let shardBudget = Budget(
            maxSteps: budget.maxSteps,
            maxDepth: budget.maxDepth,
            maxBytes: budget.maxBytes,
            maxNodes: budget.maxNodes,
            maxStates: budget.maxStates
        )

        while !frontier.isEmpty {
            try Task.checkCancellation()
            try budget.consumeSteps(operation: "TLCChecker.parallelBfs")
            let count = min(workers, frontier.count)
            let chunk = (frontier.count + count - 1) / count
            var shards: [[(Int, DenseNode)]] = []
            var offset = 0
            while offset < frontier.count {
                let end = min(frontier.count, offset + chunk)
                shards.append(frontier[offset ..< end].map { ($0, nodes[$0]) })
                offset = end
            }

            let expanded = try await expandDenseShards(
                shards,
                module: module,
                constants: constants,
                action: plan.action,
                shardBudget: shardBudget
            )

            let (nextFrontier, failure) = try mergeDenseLayer(
                expanded,
                plan: plan,
                visited: &visited,
                nodes: &nodes,
                transitions: &transitions,
                diameter: &diameter,
                vm: &vm,
                budget: &budget
            )
            if let failure { return failure }
            frontier = nextFrontier
        }
        budget = vm.budget
        return TLCResult(verdict: .ok, distinctStates: nodes.count, transitionsChecked: transitions, diameter: diameter)
    }

    // swiftlint:disable:next function_parameter_count
    private static func mergeDenseLayer(
        _ expanded: [[DenseExpandedItem]],
        plan: CompiledBFSPlan,
        visited: inout FingerprintSet,
        nodes: inout [DenseNode],
        transitions: inout Int,
        diameter: inout Int,
        vm: inout TLABytecodeVM,
        budget: inout Budget
    ) throws -> ([Int], TLCResult?) {
        let varNames = plan.action.variableNames
        var nextFrontier: [Int] = []
        for shardItems in expanded {
            for item in shardItems {
                diameter = maxDiameter(current: diameter, depth: item.depth)
                if plan.checkDeadlock && item.successors.isEmpty {
                    let trace = rebuildDenseTrace(endingAt: item.parentIdx, nodes: nodes, variableNames: varNames)
                    return (
                        [],
                        TLCResult(
                            verdict: .deadlock(trace: trace),
                            distinctStates: nodes.count,
                            transitionsChecked: transitions,
                            diameter: diameter
                        )
                    )
                }
                for (succSlots, fp) in item.successors {
                    transitions += 1
                    guard visited.insert(fp) else { continue }
                    try budget.checkStates(nodes.count + 1, operation: "TLCChecker.parallelBfs")
                    let succIdx = nodes.count
                    let succDepth = item.depth + 1
                    nodes.append(DenseNode(slots: succSlots, parent: item.parentIdx, depth: succDepth))
                    nextFrontier.append(succIdx)
                    diameter = maxDiameter(current: diameter, depth: succDepth)
                    if let failed = try checkDenseInvariants(plan.invariants, slots: succSlots, vm: &vm) {
                        let trace = rebuildDenseTrace(endingAt: succIdx, nodes: nodes, variableNames: varNames)
                        return (
                            [],
                            TLCResult(
                                verdict: .invariantViolated(name: failed, trace: trace),
                                distinctStates: nodes.count,
                                transitionsChecked: transitions,
                                diameter: diameter
                            )
                        )
                    }
                }
            }
        }
        return (nextFrontier, nil)
    }

    private static func expandDenseShards(
        _ shards: [[(Int, DenseNode)]],
        module: TLAModule,
        constants: [String: TLAValue],
        action: TLACompiledAction,
        shardBudget: Budget
    ) async throws -> [[DenseExpandedItem]] {
        let varCount = action.variableNames.count
        return try await withThrowingTaskGroup(of: (Int, [DenseExpandedItem]).self) { group in
            for (shardID, shard) in shards.enumerated() {
                group.addTask {
                    var localVM = TLABytecodeVM(module: module, constants: constants, budget: shardBudget)
                    var localSuccs: [[TLAValue]] = []
                    var localScratch: [UInt8] = []
                    localScratch.reserveCapacity(varCount * 16)
                    var items: [DenseExpandedItem] = []
                    items.reserveCapacity(shard.count)
                    for (parentIdx, node) in shard {
                        try TLAActionVM.nextSlots(from: node.slots, action: action, vm: &localVM, into: &localSuccs)
                        var hashed: [([TLAValue], Fingerprint128)] = []
                        hashed.reserveCapacity(localSuccs.count)
                        for s in localSuccs {
                            hashed.append((s, TLAState.fingerprint128(slots: s, scratch: &localScratch)))
                        }
                        items.append(DenseExpandedItem(parentIdx: parentIdx, depth: node.depth, successors: hashed))
                    }
                    return (shardID, items)
                }
            }
            var out = [[DenseExpandedItem]](repeating: [], count: shards.count)
            for try await (id, items) in group { out[id] = items }
            return out
        }
    }
}
