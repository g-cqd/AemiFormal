internal import FormalKernels
public import FormalSupport
public import TLACore

extension TLCChecker {
    private struct ExpandedItem: Sendable {
        let parentIdx: Int
        let depth: Int
        let successors: [(state: TLAState, fingerprint: Fingerprint128)]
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
        let constants = try resolveConstantsShared(config.constants, in: module, budget: &budget)
        let invDefs = try resolveInvariantsShared(config.invariants, in: module)
        let compiledInvs = try compilePredicates(invDefs, in: module, constants: constants, budget: &budget)
        let sortedVars = module.variables.sorted()
        var eval = TLAEvaluator(module: module, constants: constants, budget: budget)
        var vm = TLABytecodeVM(module: module, constants: constants, budget: budget)
        let initStates = try eval.initialStates(predicate: initBody)
        budget = eval.budget

        if let compiledAction = TLAActionCompiler.compile(
            actionExprID: nextBody,
            in: module,
            constants: constants,
            budget: &budget
        ) {
            return try await runParallelCompiledBFS(
                initStates: initStates,
                module: module,
                constants: constants,
                plan: CompiledBFSPlan(
                    action: compiledAction,
                    invariants: compiledInvs,
                    constraints: [],
                    checkDeadlock: config.checkDeadlock
                ),
                workers: workerCount,
                budget: &budget
            )
        }

        var state = MergeState()
        var frontier: [Int] = []
        if let early = try seedParallelInit(
            initStates,
            sortedVars: sortedVars,
            compiledInvs: compiledInvs,
            state: &state,
            frontier: &frontier,
            vm: &vm,
            budget: &budget
        ) {
            return early
        }

        let shardBudget = budget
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
                sortedVars: sortedVars,
                shardBudget: shardBudget
            )
            let (nextFrontier, failure) = try mergeExpandedLayer(
                expanded,
                state: &state,
                compiledInvs: compiledInvs,
                checkDeadlock: config.checkDeadlock,
                vm: &vm,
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

    // swiftlint:disable:next function_parameter_count
    private static func seedParallelInit(
        _ initStates: [TLAState],
        sortedVars: [String],
        compiledInvs: [(name: String, program: TLABytecodeProgram)],
        state: inout MergeState,
        frontier: inout [Int],
        vm: inout TLABytecodeVM,
        budget: inout Budget
    ) throws -> TLCResult? {
        var scratch: [UInt8] = []
        for s in initStates where state.visited.insert(s.fingerprint128(variableOrder: sortedVars, scratch: &scratch)) {
            try budget.checkStates(state.nodes.count + 1, operation: "TLCChecker.parallelInit")
            frontier.append(state.nodes.count)
            state.nodes.append(LayerNode(state: s, parent: nil, depth: 0))
            if let failed = try checkCompiledInvariants(compiledInvs, on: s, vm: &vm) {
                budget = vm.budget
                return TLCResult(
                    verdict: .invariantViolated(name: failed, trace: [s]),
                    distinctStates: state.nodes.count,
                    transitionsChecked: 0,
                    diameter: 0
                )
            }
        }
        return nil
    }

    private static func mergeExpandedLayer(
        _ expanded: [[ExpandedItem]],
        state: inout MergeState,
        compiledInvs: [(name: String, program: TLABytecodeProgram)],
        checkDeadlock: Bool,
        vm: inout TLABytecodeVM,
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
                for (succ, fp) in item.successors {
                    state.transitions += 1
                    guard state.visited.insert(fp) else { continue }
                    try budget.checkStates(state.nodes.count + 1, operation: "TLCChecker.parallelBfs")
                    let succIdx = state.nodes.count
                    let succDepth = item.depth + 1
                    state.nodes.append(LayerNode(state: succ, parent: item.parentIdx, depth: succDepth))
                    nextFrontier.append(succIdx)
                    state.diameter = maxDiameter(current: state.diameter, depth: succDepth)
                    if let failed = try checkCompiledInvariants(compiledInvs, on: succ, vm: &vm) {
                        budget = vm.budget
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

    // swiftlint:disable:next function_parameter_count
    private static func expandShards(
        _ shards: [[(Int, LayerNode)]],
        module: TLAModule,
        constants: [String: TLAValue],
        nextBody: Int,
        sortedVars: [String],
        shardBudget: Budget
    ) async throws -> [[ExpandedItem]] {
        try await withThrowingTaskGroup(of: (Int, [ExpandedItem]).self) { group in
            for (shardID, shard) in shards.enumerated() {
                group.addTask {
                    var localEval = TLAEvaluator(module: module, constants: constants, budget: shardBudget)
                    var scratch: [UInt8] = []
                    scratch.reserveCapacity(sortedVars.count * 24)
                    var items: [ExpandedItem] = []
                    items.reserveCapacity(shard.count)
                    for (parentIdx, node) in shard {
                        let succs = try localEval.nextStates(from: node.state, action: nextBody)
                        var hashed: [(TLAState, Fingerprint128)] = []
                        hashed.reserveCapacity(succs.count)
                        for s in succs {
                            let fp = s.fingerprint128(variableOrder: sortedVars, scratch: &scratch)
                            hashed.append((s, fp))
                        }
                        items.append(ExpandedItem(parentIdx: parentIdx, depth: node.depth, successors: hashed))
                    }
                    return (shardID, items)
                }
            }
            var expanded = [[ExpandedItem]](repeating: [], count: shards.count)
            for try await (shardID, items) in group { expanded[shardID] = items }
            return expanded
        }
    }

    private static func splitIntoShards<T>(_ items: [T], count: Int) -> [[T]] {
        guard count > 1, items.count > 1 else { return [items] }
        let chunk = (items.count + count - 1) / count
        var shards: [[T]] = []
        var offset = 0
        while offset < items.count {
            let end = min(items.count, offset + chunk)
            shards.append(Array(items[offset ..< end]))
            offset = end
        }
        return shards
    }
}
