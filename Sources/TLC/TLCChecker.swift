internal import FormalKernels
public import FormalSupport
public import TLACore

/// Explicit-state breadth-first safety model checker for TLA+ (Roadmap 0011 + 0012).
///
/// Deduplicates visited states via the SIMD SwissTable ``FingerprintSet`` and reconstructs
/// shortest counterexample traces on invariant violation or deadlock.
public enum TLCChecker {
    private struct BFSConfig {
        let nextBody: Int
        let compiledInvariants: [(name: String, program: TLABytecodeProgram)]
        let compiledConstraints: [(name: String, program: TLABytecodeProgram)]
        let sortedVars: [String]
        let viewBody: Int?
        let symmetryPerms: [[TLAValue: TLAValue]]
        let checkDeadlock: Bool
    }

    /// Computes BFS next diameter `max(current, depth)` safely (verified by `fcheck verify`).
    /// @fc:proof realizes smt2:maxDiameter
    /// @fc:spec requires: current >= 0
    /// @fc:spec requires: depth >= 0
    /// @fc:spec ensures: result >= current
    /// @fc:spec ensures: result >= depth
    public static func maxDiameter(current: Int, depth: Int) -> Int {
        if depth > current { return depth }
        return current
    }

    /// Runs explicit-state BFS safety checking for `module` under `config`.
    public static func check(
        module: TLAModule,
        config: TLAConfig,
        budget: inout Budget
    ) throws(TLAError) -> TLCResult {
        let (initBody, nextBody) = try resolveInitNext(in: module, config: config)
        let constants = try resolveConstantsShared(config.constants, in: module, budget: &budget)
        let invariants = try resolveInvariantsShared(config.invariants, in: module)
        let constraints = try resolveConstraintsShared(config.constraints, in: module)
        let viewBody = try resolveViewShared(config.viewName, in: module)
        let compiledInvs = try compilePredicates(invariants, in: module, constants: constants, budget: &budget)
        let compiledCons = try compilePredicates(constraints, in: module, constants: constants, budget: &budget)
        let sortedVars = module.variables.sorted()

        var evaluator = TLAEvaluator(module: module, constants: constants, budget: budget)
        var vm = TLABytecodeVM(module: module, constants: constants, budget: budget)
        let symmetryPerms = try resolveSymmetryShared(config.symmetryName, in: module, evaluator: &evaluator)

        let initStates = try evaluator.initialStates(predicate: initBody)
        budget = evaluator.budget

        if viewBody == nil, symmetryPerms.isEmpty,
            let compiledAction = TLAActionCompiler.compile(
                actionExprID: nextBody,
                in: module,
                constants: constants,
                budget: &budget
            )
        {
            vm.budget = budget
            let plan = CompiledBFSPlan(
                action: compiledAction,
                invariants: compiledInvs,
                constraints: compiledCons,
                checkDeadlock: config.checkDeadlock
            )
            return try runCompiledBFS(initStates: initStates, plan: plan, vm: &vm, budget: &budget)
        }

        var visited = FingerprintSet(initialCapacity: 64)
        var nodes: [LayerNode] = []
        var fpScratch: [UInt8] = []
        fpScratch.reserveCapacity(sortedVars.count * 24)

        for state in initStates where try satisfiesCompiledConstraints(compiledCons, on: state, vm: &vm) {
            let fp = try fastFingerprint(
                state,
                sortedVars: sortedVars,
                viewBody: viewBody,
                symmetryPerms: symmetryPerms,
                scratch: &fpScratch,
                evaluator: &evaluator
            )
            guard visited.insert(fp) else { continue }
            do { try budget.checkStates(nodes.count + 1, operation: "TLCChecker.init") } catch { throw .limit(error) }
            nodes.append(LayerNode(state: state, parent: nil, depth: 0))
            if let failed = try checkCompiledInvariants(compiledInvs, on: state, vm: &vm) {
                budget = evaluator.budget
                return TLCResult(
                    verdict: .invariantViolated(name: failed, trace: [state]),
                    distinctStates: nodes.count,
                    transitionsChecked: 0,
                    diameter: 0
                )
            }
        }
        let bfsConfig = BFSConfig(
            nextBody: nextBody,
            compiledInvariants: compiledInvs,
            compiledConstraints: compiledCons,
            sortedVars: sortedVars,
            viewBody: viewBody,
            symmetryPerms: symmetryPerms,
            checkDeadlock: config.checkDeadlock
        )
        return try runBFS(
            nodes: &nodes,
            visited: &visited,
            config: bfsConfig,
            evaluator: &evaluator,
            vm: &vm,
            fpScratch: &fpScratch,
            budget: &budget
        )
    }

    // swiftlint:disable:next function_parameter_count
    private static func runBFS(
        nodes: inout [LayerNode],
        visited: inout FingerprintSet,
        config: BFSConfig,
        evaluator: inout TLAEvaluator,
        vm: inout TLABytecodeVM,
        fpScratch: inout [UInt8],
        budget: inout Budget
    ) throws(TLAError) -> TLCResult {
        var head = 0
        var transitions = 0
        var diameter = 0

        while head < nodes.count {
            do { try budget.consumeSteps(operation: "TLCChecker.bfs") } catch { throw .limit(error) }
            let currentIdx = head
            head += 1
            let current = nodes[currentIdx]
            diameter = maxDiameter(current: diameter, depth: current.depth)

            let successors = try evaluator.nextStates(from: current.state, action: config.nextBody)
            budget = evaluator.budget
            if config.checkDeadlock && successors.isEmpty {
                let trace = rebuildLayerTrace(endingAt: currentIdx, nodes: nodes)
                return TLCResult(
                    verdict: .deadlock(trace: trace),
                    distinctStates: nodes.count,
                    transitionsChecked: transitions,
                    diameter: diameter
                )
            }
            for succ in successors where try satisfiesCompiledConstraints(config.compiledConstraints, on: succ, vm: &vm)
            {
                transitions += 1
                let fp = try fastFingerprint(
                    succ,
                    sortedVars: config.sortedVars,
                    viewBody: config.viewBody,
                    symmetryPerms: config.symmetryPerms,
                    scratch: &fpScratch,
                    evaluator: &evaluator
                )
                guard visited.insert(fp) else { continue }
                do { try budget.checkStates(nodes.count + 1, operation: "TLCChecker.bfs") } catch {
                    throw .limit(error)
                }
                let succIdx = nodes.count
                let succDepth = current.depth + 1
                nodes.append(LayerNode(state: succ, parent: currentIdx, depth: succDepth))
                diameter = maxDiameter(current: diameter, depth: succDepth)
                if let failed = try checkCompiledInvariants(config.compiledInvariants, on: succ, vm: &vm) {
                    budget = evaluator.budget
                    let trace = rebuildLayerTrace(endingAt: succIdx, nodes: nodes)
                    return TLCResult(
                        verdict: .invariantViolated(name: failed, trace: trace),
                        distinctStates: nodes.count,
                        transitionsChecked: transitions,
                        diameter: diameter
                    )
                }
            }
        }
        budget = evaluator.budget
        return TLCResult(verdict: .ok, distinctStates: nodes.count, transitionsChecked: transitions, diameter: diameter)
    }

    // swiftlint:disable:next function_parameter_count
    private static func fastFingerprint(
        _ state: TLAState,
        sortedVars: [String],
        viewBody: Int?,
        symmetryPerms: [[TLAValue: TLAValue]],
        scratch: inout [UInt8],
        evaluator: inout TLAEvaluator
    ) throws(TLAError) -> Fingerprint128 {
        if viewBody == nil && symmetryPerms.isEmpty {
            return state.fingerprint128(variableOrder: sortedVars, scratch: &scratch)
        }
        return try canonicalFingerprint(
            state,
            viewBody: viewBody,
            symmetryPerms: symmetryPerms,
            evaluator: &evaluator
        )
    }
}
