internal import FormalKernels
public import FormalSupport
public import TLACore

extension TLCChecker {
    private struct ExpandedItem: Sendable {
        let parentIdx: Int
        let depth: Int
        let successors: [TLAState]
    }

    private struct MergeState {
        var visited = FingerprintSet(initialCapacity: 64)
        var nodes: [LayerNode] = []
        var transitions = 0
        var diameter = 0
    }

    /// Parallel level-synchronous explicit-state BFS safety checker using Swift 6 structured concurrency
    /// (Roadmaps 0013 & 0042).
    public static func checkParallel(
        module: TLAModule,
        config: TLAConfig,
        workers: Int = 4,
        budget: inout Budget
    ) async throws -> TLCResult {
        let workerCount = max(1, workers)
        if workerCount == 1 || !config.constraints.isEmpty || config.viewName != nil || config.symmetryName != nil {
            return try check(module: module, config: config, budget: &budget)
        }
        let (initBody, nextBody) = try resolveInitNext(in: module, config: config)
        let constants = try resolveConstantsShared(config.constants, budget: &budget)
        let invDefs = try resolveInvariantsShared(config.invariants, in: module)
        var eval = TLAEvaluator(module: module, constants: constants, budget: budget)
        let initStates = try eval.initialStates(predicate: initBody)
        budget = eval.budget

        var state = MergeState()
        var frontier: [Int] = []
        for s in initStates where state.visited.insert(s.fingerprint128) {
            try budget.checkStates(state.nodes.count + 1, operation: "TLCChecker.parallelInit")
            frontier.append(state.nodes.count)
            state.nodes.append(LayerNode(state: s, parent: nil, depth: 0))
            if let failed = try checkInvShared(invDefs, on: s, evaluator: &eval) {
                budget = eval.budget
                return TLCResult(
                    verdict: .invariantViolated(name: failed, trace: [s]),
                    distinctStates: state.nodes.count,
                    transitionsChecked: 0,
                    diameter: 0
                )
            }
        }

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
            let layerNodes = frontier.map { ($0, state.nodes[$0]) }
            let shards = splitIntoShards(layerNodes, count: min(workerCount, layerNodes.count))
            let expanded = try await expandShards(
                shards,
                module: module,
                constants: constants,
                nextBody: nextBody,
                shardBudget: shardBudget
            )
            let (nextFrontier, failure) = try mergeExpandedLayer(
                expanded,
                state: &state,
                invariants: invDefs,
                checkDeadlock: config.checkDeadlock,
                eval: &eval,
                budget: &budget
            )
            if let failure { return failure }
            frontier = nextFrontier
        }
        budget = eval.budget
        return TLCResult(
            verdict: .ok,
            distinctStates: state.nodes.count,
            transitionsChecked: state.transitions,
            diameter: state.diameter
        )
    }

    private static func mergeExpandedLayer(
        _ expanded: [[ExpandedItem]],
        state: inout MergeState,
        invariants: [(name: String, body: Int)],
        checkDeadlock: Bool,
        eval: inout TLAEvaluator,
        budget: inout Budget
    ) throws -> ([Int], TLCResult?) {
        var nextFrontier: [Int] = []
        for shardItems in expanded {
            for item in shardItems {
                state.diameter = maxDiameter(current: state.diameter, depth: item.depth)
                if checkDeadlock && item.successors.isEmpty {
                    let trace = rebuildLayerTrace(endingAt: item.parentIdx, nodes: state.nodes)
                    return (
                        [],
                        TLCResult(
                            verdict: .deadlock(trace: trace),
                            distinctStates: state.nodes.count,
                            transitionsChecked: state.transitions,
                            diameter: state.diameter
                        )
                    )
                }
                for succ in item.successors {
                    state.transitions += 1
                    guard state.visited.insert(succ.fingerprint128) else { continue }
                    try budget.checkStates(state.nodes.count + 1, operation: "TLCChecker.parallelBfs")
                    let succIdx = state.nodes.count
                    let succDepth = item.depth + 1
                    state.nodes.append(LayerNode(state: succ, parent: item.parentIdx, depth: succDepth))
                    nextFrontier.append(succIdx)
                    state.diameter = maxDiameter(current: state.diameter, depth: succDepth)
                    if let failed = try checkInvShared(invariants, on: succ, evaluator: &eval) {
                        budget = eval.budget
                        let trace = rebuildLayerTrace(endingAt: succIdx, nodes: state.nodes)
                        return (
                            [],
                            TLCResult(
                                verdict: .invariantViolated(name: failed, trace: trace),
                                distinctStates: state.nodes.count,
                                transitionsChecked: state.transitions,
                                diameter: state.diameter
                            )
                        )
                    }
                }
            }
        }
        return (nextFrontier, nil)
    }

    private static func expandShards(
        _ shards: [[(Int, LayerNode)]],
        module: TLAModule,
        constants: [String: TLAValue],
        nextBody: Int,
        shardBudget: Budget
    ) async throws -> [[ExpandedItem]] {
        try await withThrowingTaskGroup(of: (Int, [ExpandedItem]).self) { group in
            for (shardID, shard) in shards.enumerated() {
                group.addTask {
                    var workerEval = TLAEvaluator(module: module, constants: constants, budget: shardBudget)
                    var local: [ExpandedItem] = []
                    local.reserveCapacity(shard.count)
                    for (idx, node) in shard {
                        let succs = try workerEval.nextStates(from: node.state, action: nextBody)
                        local.append(ExpandedItem(parentIdx: idx, depth: node.depth, successors: succs))
                    }
                    return (shardID, local)
                }
            }
            var ordered = [[ExpandedItem]](repeating: [], count: shards.count)
            for try await (shardID, items) in group { ordered[shardID] = items }
            return ordered
        }
    }

    private static func splitIntoShards<T>(_ items: [T], count: Int) -> [[T]] {
        let size = max(1, (items.count + count - 1) / count)
        var shards: [[T]] = []
        var offset = 0
        while offset < items.count {
            let end = min(items.count, offset + size)
            shards.append(Array(items[offset ..< end]))
            offset = end
        }
        return shards
    }
}
