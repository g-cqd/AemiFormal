internal import FormalKernels
public import FormalSupport
public import TLACore

extension TLCChecker {
    /// Memory-bounded explicit-state BFS that retains ONLY the active BFS frontier and the
    /// 17-byte-per-slot SIMD16 ``FingerprintSet``, releasing expanded state arrays every level.
    ///
    /// Designed for 10M–100M state verification where storing every parent state for trace
    /// reconstruction would exceed RAM. On invariant violation or deadlock, reports the failing
    /// state directly in a 1-element trace.
    public static func checkFrontierOnly(
        module: TLAModule,
        config: TLAConfig,
        budget: inout Budget
    ) throws(TLAError) -> TLCResult {
        if config.viewName != nil || config.symmetryName != nil {
            return try check(module: module, config: config, budget: &budget)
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
            return try check(module: module, config: config, budget: &budget)
        }

        let plan = CompiledBFSPlan(
            action: compiledAction,
            invariants: compiledInvs,
            constraints: compiledCons,
            checkDeadlock: config.checkDeadlock
        )
        var vm = TLABytecodeVM(module: module, constants: constants, budget: budget)
        return try runFrontierOnlyLoop(initStates: initStates, plan: plan, vm: &vm, budget: &budget)
    }

    private static func runFrontierOnlyLoop(
        initStates: [TLAState],
        plan: CompiledBFSPlan,
        vm: inout TLABytecodeVM,
        budget: inout Budget
    ) throws(TLAError) -> TLCResult {
        let varNames = plan.action.variableNames
        var visited = FingerprintSet(initialCapacity: 64)
        var currentFrontier: [[TLAValue]] = []
        var nextFrontier: [[TLAValue]] = []
        var fpScratch: [UInt8] = []
        fpScratch.reserveCapacity(varNames.count * 16)

        for state in initStates {
            let slots = packDense(state, variableNames: varNames)
            guard try checkDenseConstraints(plan.constraints, slots: slots, vm: &vm) else { continue }
            guard visited.insert(TLAState.fingerprint128(slots: slots, scratch: &fpScratch)) else { continue }
            do { try budget.checkStates(visited.count, operation: "TLCChecker.frontierInit") } catch {
                throw .limit(error)
            }
            if let failed = try checkDenseInvariants(plan.invariants, slots: slots, vm: &vm) {
                budget = vm.budget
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
        var succBuf: [[TLAValue]] = []
        succBuf.reserveCapacity(plan.action.disjuncts.count)

        while !currentFrontier.isEmpty {
            nextFrontier.removeAll(keepingCapacity: true)
            for slots in currentFrontier {
                if let failure = try expandFrontierState(
                    slots,
                    depth: depth,
                    plan: plan,
                    visited: &visited,
                    nextFrontier: &nextFrontier,
                    transitions: &transitions,
                    succBuf: &succBuf,
                    fpScratch: &fpScratch,
                    vm: &vm,
                    budget: &budget
                ) {
                    return failure
                }
            }
            currentFrontier.removeAll(keepingCapacity: true)
            swap(&currentFrontier, &nextFrontier)
            if !currentFrontier.isEmpty { depth += 1 }
        }
        budget = vm.budget
        return TLCResult(verdict: .ok, distinctStates: visited.count, transitionsChecked: transitions, diameter: depth)
    }

    // swiftlint:disable:next function_parameter_count
    private static func expandFrontierState(
        _ slots: [TLAValue],
        depth: Int,
        plan: CompiledBFSPlan,
        visited: inout FingerprintSet,
        nextFrontier: inout [[TLAValue]],
        transitions: inout Int,
        succBuf: inout [[TLAValue]],
        fpScratch: inout [UInt8],
        vm: inout TLABytecodeVM,
        budget: inout Budget
    ) throws(TLAError) -> TLCResult? {
        do { try budget.consumeSteps(operation: "TLCChecker.frontierBfs") } catch { throw .limit(error) }
        try TLAActionVM.nextSlots(from: slots, action: plan.action, vm: &vm, into: &succBuf)
        let varNames = plan.action.variableNames
        if plan.checkDeadlock && succBuf.isEmpty {
            budget = vm.budget
            return TLCResult(
                verdict: .deadlock(trace: [TLAState.fromSlots(slots, variableNames: varNames)]),
                distinctStates: visited.count,
                transitionsChecked: transitions,
                diameter: depth
            )
        }
        for succSlots in succBuf {
            if !plan.constraints.isEmpty {
                guard try checkDenseConstraints(plan.constraints, slots: succSlots, vm: &vm) else { continue }
            }
            transitions += 1
            guard visited.insert(TLAState.fingerprint128(slots: succSlots, scratch: &fpScratch)) else { continue }
            do { try budget.checkStates(visited.count, operation: "TLCChecker.frontierBfs") } catch {
                throw .limit(error)
            }
            if let failed = try checkDenseInvariants(plan.invariants, slots: succSlots, vm: &vm) {
                budget = vm.budget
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
        return nil
    }
}
