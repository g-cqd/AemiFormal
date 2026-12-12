internal import FormalKernels
public import FormalSupport
public import TLACore

/// Result of an ample-set Partial-Order Reduction (POR) BFS check (Roadmap 0031).
public struct TLCPORResult: Equatable, Sendable {
    public let result: TLCResult
    public let ampleReductions: Int
}

extension TLCChecker {
    private struct PORContext {
        let footprints: [PORActionFootprint]
        let independentMask: [Bool]
        let invariants: [(name: String, body: Int)]
        let constraints: [(name: String, body: Int)]
        let checkDeadlock: Bool
    }

    /// Explicit-state BFS with static independence analysis & C0–C3 ample-set Partial-Order
    /// Reduction (Roadmap 0031). Preserves invariant safety and deadlock freedom while drastically
    /// pruning redundant interleavings of independent disjunct actions.
    public static func checkWithPOR(
        module: TLAModule,
        config: TLAConfig,
        budget: inout Budget
    ) throws(TLAError) -> TLCPORResult {
        let (initBody, nextBody) = try resolveInitNext(in: module, config: config)
        let constants = try resolveConstantsShared(config.constants, budget: &budget)
        let invariants = try resolveInvariantsShared(config.invariants, in: module)
        let constraints = try resolveConstraintsShared(config.constraints, in: module)
        var evaluator = TLAEvaluator(module: module, constants: constants, budget: budget)

        let disjuncts = splitDisjuncts(exprID: nextBody, in: module)
        let footprints = disjuncts.map { computeFootprint(exprID: $0, in: module) }
        let invReads = computeInvariantReads(invariants: invariants, in: module)
        let independentMask = computeIndependentMask(footprints: footprints, invReads: invReads)

        let ctx = PORContext(
            footprints: footprints,
            independentMask: independentMask,
            invariants: invariants,
            constraints: constraints,
            checkDeadlock: config.checkDeadlock
        )

        let initStates = try evaluator.initialStates(predicate: initBody)
        budget = evaluator.budget
        var visited = FingerprintSet(initialCapacity: 64)
        var nodes: [TLCCheckpoint.Node] = []

        if let early = try seedPORInitStates(
            initStates,
            context: ctx,
            visited: &visited,
            nodes: &nodes,
            evaluator: &evaluator
        ) {
            return early
        }

        return try runPORBFS(
            context: ctx,
            visited: &visited,
            nodes: &nodes,
            evaluator: &evaluator,
            budget: &budget
        )
    }

    private static func seedPORInitStates(
        _ initStates: [TLAState],
        context: PORContext,
        visited: inout FingerprintSet,
        nodes: inout [TLCCheckpoint.Node],
        evaluator: inout TLAEvaluator
    ) throws(TLAError) -> TLCPORResult? {
        for st in initStates where try satisfiesConstraints(context.constraints, on: st, evaluator: &evaluator) {
            let fp = st.fingerprint128
            guard visited.insert(fp) else { continue }
            nodes.append(TLCCheckpoint.Node(state: st, parent: nil, depth: 0, fingerprint: fp))
            if let failed = try checkInvShared(context.invariants, on: st, evaluator: &evaluator) {
                return TLCPORResult(
                    result: TLCResult(
                        verdict: .invariantViolated(name: failed, trace: [st]),
                        distinctStates: nodes.count,
                        transitionsChecked: 0,
                        diameter: 0
                    ),
                    ampleReductions: 0
                )
            }
        }
        return nil
    }

    private static func runPORBFS(
        context: PORContext,
        visited: inout FingerprintSet,
        nodes: inout [TLCCheckpoint.Node],
        evaluator: inout TLAEvaluator,
        budget: inout Budget
    ) throws(TLAError) -> TLCPORResult {
        var head = 0
        var transitions = 0
        var diameter = 0
        var reductions = 0

        while head < nodes.count {
            do { try budget.consumeSteps(operation: "TLCChecker.por") } catch { throw .limit(error) }
            let curIdx = head
            head += 1
            let current = nodes[curIdx]
            diameter = maxDiameter(current: diameter, depth: current.depth)

            let (successors, didReduce) = try ampleSuccessors(
                from: current.state,
                footprints: context.footprints,
                independentMask: context.independentMask,
                visited: visited,
                evaluator: &evaluator
            )
            budget = evaluator.budget
            if didReduce { reductions += 1 }

            if context.checkDeadlock && successors.isEmpty {
                let trace = buildPORTrace(endingAt: curIdx, nodes: nodes)
                return TLCPORResult(
                    result: TLCResult(
                        verdict: .deadlock(trace: trace),
                        distinctStates: nodes.count,
                        transitionsChecked: transitions,
                        diameter: diameter
                    ),
                    ampleReductions: reductions
                )
            }

            for succ in successors where try satisfiesConstraints(context.constraints, on: succ, evaluator: &evaluator)
            {
                transitions += 1
                let fp = succ.fingerprint128
                guard visited.insert(fp) else { continue }
                let succIdx = nodes.count
                let succDepth = current.depth + 1
                nodes.append(TLCCheckpoint.Node(state: succ, parent: curIdx, depth: succDepth, fingerprint: fp))
                diameter = maxDiameter(current: diameter, depth: succDepth)
                if let failed = try checkInvShared(context.invariants, on: succ, evaluator: &evaluator) {
                    let trace = buildPORTrace(endingAt: succIdx, nodes: nodes)
                    return TLCPORResult(
                        result: TLCResult(
                            verdict: .invariantViolated(name: failed, trace: trace),
                            distinctStates: nodes.count,
                            transitionsChecked: transitions,
                            diameter: diameter
                        ),
                        ampleReductions: reductions
                    )
                }
            }
        }
        return TLCPORResult(
            result: TLCResult(
                verdict: .ok,
                distinctStates: nodes.count,
                transitionsChecked: transitions,
                diameter: diameter
            ),
            ampleReductions: reductions
        )
    }
}
