internal import FormalKernels
public import FormalSupport
public import TLACore

extension TLCChecker {
    private struct FrontierShardOut: Sendable {
        let deadState: [TLAValue]?
        let successors: [(slots: [TLAValue], fingerprint: Fingerprint128)]
    }

    /// Parallel level-synchronous frontier-only BFS combining multi-core shard expansion with
    /// O(frontier) state memory (expanded layers are dropped every BFS level).
    public static func checkFrontierOnlyParallel(
        module: TLAModule,
        config: TLAConfig,
        workers: Int = 4,
        budget: inout Budget
    ) async throws -> TLCResult {
        let workerCount = max(1, workers)
        if workerCount == 1 {
            return try checkFrontierOnly(module: module, config: config, budget: &budget)
        }
        if config.viewName != nil || config.symmetryName != nil {
            return try await checkParallel(module: module, config: config, workers: workerCount, budget: &budget)
        }
        let (initBody, nextBody) = try resolveInitNext(in: module, config: config)
        let constants = try resolveConstantsShared(config.constants, in: module, budget: &budget)
        let invariants = try resolveInvariantsShared(config.invariants, in: module)
        let constraints = try resolveConstraintsShared(config.constraints, in: module)
        let compiledInvs = try compilePredicates(invariants, in: module, constants: constants, budget: &budget)
        let compiledCons = try compilePredicates(constraints, in: module, constants: constants, budget: &budget)

        var evaluator = TLAEvaluator(module: module, constants: constants, budget: budget)
        let initStates = try evaluator.initialStates(predicate: initBody)
        budget = evaluator.budget

        guard
            let compiledAction = TLAActionCompiler.compile(
                actionExprID: nextBody,
                in: module,
                constants: constants,
                budget: &budget
            )
        else {
            return try await checkParallel(module: module, config: config, workers: workerCount, budget: &budget)
        }

        let plan = CompiledBFSPlan(
            action: compiledAction,
            invariants: compiledInvs,
            constraints: compiledCons,
            checkDeadlock: config.checkDeadlock
        )
        return try await runFrontierParallelLoop(
            initStates: initStates,
            module: module,
            constants: constants,
            plan: plan,
            workers: workerCount,
            budget: &budget
        )
    }

    // swiftlint:disable:next function_parameter_count
    private static func runFrontierParallelLoop(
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
        var currentFrontier: [[TLAValue]] = []
        var nextFrontier: [[TLAValue]] = []
        var fpScratch: [UInt8] = []
        fpScratch.reserveCapacity(varNames.count * 16)

        for state in initStates {
            let slots = packDense(state, variableNames: varNames)
            guard try checkDenseConstraints(plan.constraints, slots: slots, vm: &vm) else { continue }
            guard visited.insert(TLAState.fingerprint128(slots: slots, scratch: &fpScratch)) else { continue }
            try budget.checkStates(visited.count, operation: "TLCChecker.frontierParallelInit")
            if let failed = try checkDenseInvariants(plan.invariants, slots: slots, vm: &vm) {
                return TLCResult(
                    verdict: .invariantViolated(name: failed, trace: [state]),
                    distinctStates: visited.count,
                    transitionsChecked: 0,
                    diameter: 0
                )
            }
            currentFrontier.append(slots)
        }

        var transitions = 0
        var depth = 0
        let shardBudget = budget

        while !currentFrontier.isEmpty {
            try Task.checkCancellation()
            try budget.consumeSteps(operation: "TLCChecker.frontierParallelBfs")
            let outputs = try await expandFrontierShards(
                currentFrontier,
                workers: workers,
                module: module,
                constants: constants,
                plan: plan,
                shardBudget: shardBudget
            )
            nextFrontier.removeAll(keepingCapacity: true)
            if let failure = try mergeFrontierOutputs(
                outputs,
                depth: depth,
                plan: plan,
                visited: &visited,
                nextFrontier: &nextFrontier,
                transitions: &transitions,
                vm: &vm,
                budget: &budget
            ) {
                return failure
            }
            currentFrontier.removeAll(keepingCapacity: true)
            swap(&currentFrontier, &nextFrontier)
            if !currentFrontier.isEmpty { depth += 1 }
        }
        budget = vm.budget
        return TLCResult(verdict: .ok, distinctStates: visited.count, transitionsChecked: transitions, diameter: depth)
    }

    // swiftlint:disable:next function_parameter_count
    private static func expandFrontierShards(
        _ frontier: [[TLAValue]],
        workers: Int,
        module: TLAModule,
        constants: [String: TLAValue],
        plan: CompiledBFSPlan,
        shardBudget: Budget
    ) async throws -> [FrontierShardOut] {
        let count = min(workers, frontier.count)
        let chunk = (frontier.count + count - 1) / count
        let varCount = plan.action.variableNames.count
        var ranges: [Range<Int>] = []
        var offset = 0
        while offset < frontier.count {
            let end = min(frontier.count, offset + chunk)
            ranges.append(offset ..< end)
            offset = end
        }
        return try await withThrowingTaskGroup(of: (Int, FrontierShardOut).self) { group in
            for (shardID, range) in ranges.enumerated() {
                let slice = Array(frontier[range])
                group.addTask {
                    var localVM = TLABytecodeVM(module: module, constants: constants, budget: shardBudget)
                    var succBuf: [[TLAValue]] = []
                    var scratch: [UInt8] = []
                    scratch.reserveCapacity(varCount * 16)
                    var out: [([TLAValue], Fingerprint128)] = []
                    out.reserveCapacity(slice.count * max(1, plan.action.disjuncts.count))
                    var dead: [TLAValue]?
                    for slots in slice {
                        try TLAActionVM.nextSlots(from: slots, action: plan.action, vm: &localVM, into: &succBuf)
                        if plan.checkDeadlock && succBuf.isEmpty && dead == nil {
                            dead = slots
                            break
                        }
                        for s in succBuf {
                            if !plan.constraints.isEmpty {
                                guard try checkDenseConstraints(plan.constraints, slots: s, vm: &localVM) else {
                                    continue
                                }
                            }
                            out.append((s, TLAState.fingerprint128(slots: s, scratch: &scratch)))
                        }
                    }
                    return (shardID, FrontierShardOut(deadState: dead, successors: out))
                }
            }
            var ordered = [FrontierShardOut](
                repeating: FrontierShardOut(deadState: nil, successors: []),
                count: ranges.count
            )
            for try await (id, item) in group { ordered[id] = item }
            return ordered
        }
    }

    // swiftlint:disable:next function_parameter_count
    private static func mergeFrontierOutputs(
        _ outputs: [FrontierShardOut],
        depth: Int,
        plan: CompiledBFSPlan,
        visited: inout FingerprintSet,
        nextFrontier: inout [[TLAValue]],
        transitions: inout Int,
        vm: inout TLABytecodeVM,
        budget: inout Budget
    ) throws -> TLCResult? {
        let varNames = plan.action.variableNames
        for shard in outputs {
            if let dead = shard.deadState {
                return TLCResult(
                    verdict: .deadlock(trace: [TLAState.fromSlots(dead, variableNames: varNames)]),
                    distinctStates: visited.count,
                    transitionsChecked: transitions,
                    diameter: depth
                )
            }
            for (succSlots, fp) in shard.successors {
                transitions += 1
                guard visited.insert(fp) else { continue }
                try budget.checkStates(visited.count, operation: "TLCChecker.frontierParallelBfs")
                if let failed = try checkDenseInvariants(plan.invariants, slots: succSlots, vm: &vm) {
                    return TLCResult(
                        verdict: .invariantViolated(
                            name: failed,
                            trace: [TLAState.fromSlots(succSlots, variableNames: varNames)]
                        ),
                        distinctStates: visited.count,
                        transitionsChecked: transitions,
                        diameter: depth + 1
                    )
                }
                nextFrontier.append(succSlots)
            }
        }
        return nil
    }
}
