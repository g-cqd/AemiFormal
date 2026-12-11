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
        let invariants: [(name: String, body: Int)]
        let constraints: [(name: String, body: Int)]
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
        let constants = try resolveConstantsShared(config.constants, budget: &budget)
        let invariants = try resolveInvariantsShared(config.invariants, in: module)
        let constraints = try resolveConstraintsShared(config.constraints, in: module)
        let viewBody = try resolveViewShared(config.viewName, in: module)
        var evaluator = TLAEvaluator(module: module, constants: constants, budget: budget)
        let symmetryPerms = try resolveSymmetryShared(config.symmetryName, in: module, evaluator: &evaluator)

        let initStates = try evaluator.initialStates(predicate: initBody)
        budget = evaluator.budget

        var visited = FingerprintSet(initialCapacity: 64)
        var nodes: [LayerNode] = []
        for state in initStates where try satisfiesConstraints(constraints, on: state, evaluator: &evaluator) {
            let fp = try canonicalFingerprint(
                state,
                viewBody: viewBody,
                symmetryPerms: symmetryPerms,
                evaluator: &evaluator
            )
            guard visited.insert(fp) else { continue }
            do { try budget.checkStates(nodes.count + 1, operation: "TLCChecker.init") } catch { throw .limit(error) }
            nodes.append(LayerNode(state: state, parent: nil, depth: 0))
            if let failed = try checkInvShared(invariants, on: state, evaluator: &evaluator) {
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
            invariants: invariants,
            constraints: constraints,
            viewBody: viewBody,
            symmetryPerms: symmetryPerms,
            checkDeadlock: config.checkDeadlock
        )
        return try runBFS(nodes: &nodes, visited: &visited, config: bfsConfig, evaluator: &evaluator, budget: &budget)
    }

    private static func runBFS(
        nodes: inout [LayerNode],
        visited: inout FingerprintSet,
        config: BFSConfig,
        evaluator: inout TLAEvaluator,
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
            for succ in successors where try satisfiesConstraints(config.constraints, on: succ, evaluator: &evaluator) {
                transitions += 1
                let fp = try canonicalFingerprint(
                    succ,
                    viewBody: config.viewBody,
                    symmetryPerms: config.symmetryPerms,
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
                if let failed = try checkInvShared(config.invariants, on: succ, evaluator: &evaluator) {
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
}
