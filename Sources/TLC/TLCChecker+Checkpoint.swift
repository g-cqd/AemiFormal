internal import FormalKernels
public import FormalSupport
public import TLACore

/// Outcome of a resumable ``TLCChecker`` BFS run (Roadmap 0015).
public enum TLCCheckpointOutcome: Equatable, Sendable {
    case completed(TLCResult)
    case checkpointed(TLCCheckpoint)
}

extension TLCChecker {
    private struct ResumableContext {
        let nextBody: Int
        let invariants: [(name: String, body: Int)]
        let constraints: [(name: String, body: Int)]
        let viewBody: Int?
        let symmetryPerms: [[TLAValue: TLAValue]]
        let checkDeadlock: Bool
    }

    private struct ResumableState {
        var nodes: [TLCCheckpoint.Node]
        var visited: FingerprintSet
        var head: Int
        var transitions: Int
        var diameter: Int
    }

    /// Runs explicit-state BFS checking, optionally resuming from `checkpoint` and stopping with a
    /// durable ``TLCCheckpoint`` after `maxExpansions` frontier nodes have been expanded.
    public static func checkResumable(
        module: TLAModule,
        config: TLAConfig,
        resumeFrom checkpoint: TLCCheckpoint? = nil,
        maxExpansions: Int? = nil,
        budget: inout Budget
    ) throws(TLAError) -> TLCCheckpointOutcome {
        let (initBody, nextBody) = try resolveInitNext(in: module, config: config)
        let constants = try resolveConstantsShared(config.constants, budget: &budget)
        let invariants = try resolveInvariantsShared(config.invariants, in: module)
        let constraints = try resolveConstraintsShared(config.constraints, in: module)
        let viewBody = try resolveViewShared(config.viewName, in: module)
        var evaluator = TLAEvaluator(module: module, constants: constants, budget: budget)
        let symmetryPerms = try resolveSymmetryShared(config.symmetryName, in: module, evaluator: &evaluator)

        let ctx = ResumableContext(
            nextBody: nextBody,
            invariants: invariants,
            constraints: constraints,
            viewBody: viewBody,
            symmetryPerms: symmetryPerms,
            checkDeadlock: config.checkDeadlock
        )

        var state: ResumableState
        if let cp = checkpoint {
            state = restoreState(from: cp)
        } else {
            let initResult = try initializeResumable(
                initBody: initBody,
                ctx: ctx,
                evaluator: &evaluator,
                budget: &budget
            )
            switch initResult {
                case .earlyResult(let res): return .completed(res)
                case .ready(let s): state = s
            }
        }
        return try stepResumable(
            state: &state,
            ctx: ctx,
            maxExpansions: maxExpansions,
            evaluator: &evaluator,
            budget: &budget
        )
    }

    private enum InitOutcome {
        case earlyResult(TLCResult)
        case ready(ResumableState)
    }

    private static func restoreState(from cp: TLCCheckpoint) -> ResumableState {
        var visited = FingerprintSet(initialCapacity: max(64, cp.nodes.count * 2))
        for node in cp.nodes { _ = visited.insert(node.fingerprint) }
        return ResumableState(
            nodes: cp.nodes,
            visited: visited,
            head: cp.head,
            transitions: cp.transitionsChecked,
            diameter: cp.diameter
        )
    }

    private static func initializeResumable(
        initBody: Int,
        ctx: ResumableContext,
        evaluator: inout TLAEvaluator,
        budget: inout Budget
    ) throws(TLAError) -> InitOutcome {
        let initStates = try evaluator.initialStates(predicate: initBody)
        budget = evaluator.budget
        var visited = FingerprintSet(initialCapacity: 64)
        var nodes: [TLCCheckpoint.Node] = []

        for st in initStates where try satisfiesConstraints(ctx.constraints, on: st, evaluator: &evaluator) {
            let fp = try canonicalFingerprint(
                st,
                viewBody: ctx.viewBody,
                symmetryPerms: ctx.symmetryPerms,
                evaluator: &evaluator
            )
            guard visited.insert(fp) else { continue }
            do { try budget.checkStates(nodes.count + 1, operation: "TLCChecker.init") } catch { throw .limit(error) }
            nodes.append(TLCCheckpoint.Node(state: st, parent: nil, depth: 0, fingerprint: fp))
            if let failed = try checkInvShared(ctx.invariants, on: st, evaluator: &evaluator) {
                budget = evaluator.budget
                return .earlyResult(
                    TLCResult(
                        verdict: .invariantViolated(name: failed, trace: [st]),
                        distinctStates: nodes.count,
                        transitionsChecked: 0,
                        diameter: 0
                    )
                )
            }
        }
        return .ready(ResumableState(nodes: nodes, visited: visited, head: 0, transitions: 0, diameter: 0))
    }

    private static func stepResumable(
        state: inout ResumableState,
        ctx: ResumableContext,
        maxExpansions: Int?,
        evaluator: inout TLAEvaluator,
        budget: inout Budget
    ) throws(TLAError) -> TLCCheckpointOutcome {
        var expanded = 0
        while state.head < state.nodes.count {
            if let limit = maxExpansions, expanded >= limit {
                budget = evaluator.budget
                return .checkpointed(
                    TLCCheckpoint(
                        head: state.head,
                        transitionsChecked: state.transitions,
                        diameter: state.diameter,
                        nodes: state.nodes
                    )
                )
            }
            do { try budget.consumeSteps(operation: "TLCChecker.bfs") } catch { throw .limit(error) }
            let currentIdx = state.head
            state.head += 1
            expanded += 1
            let current = state.nodes[currentIdx]
            state.diameter = maxDiameter(current: state.diameter, depth: current.depth)

            let successors = try evaluator.nextStates(from: current.state, action: ctx.nextBody)
            budget = evaluator.budget
            if ctx.checkDeadlock && successors.isEmpty {
                let trace = rebuildCheckpointTrace(endingAt: currentIdx, nodes: state.nodes)
                return .completed(
                    TLCResult(
                        verdict: .deadlock(trace: trace),
                        distinctStates: state.nodes.count,
                        transitionsChecked: state.transitions,
                        diameter: state.diameter
                    )
                )
            }
            for succ in successors where try satisfiesConstraints(ctx.constraints, on: succ, evaluator: &evaluator) {
                state.transitions += 1
                let fp = try canonicalFingerprint(
                    succ,
                    viewBody: ctx.viewBody,
                    symmetryPerms: ctx.symmetryPerms,
                    evaluator: &evaluator
                )
                guard state.visited.insert(fp) else { continue }
                do { try budget.checkStates(state.nodes.count + 1, operation: "TLCChecker.bfs") } catch {
                    throw .limit(error)
                }
                let succIdx = state.nodes.count
                let succDepth = current.depth + 1
                state.nodes.append(
                    TLCCheckpoint.Node(state: succ, parent: currentIdx, depth: succDepth, fingerprint: fp)
                )
                state.diameter = maxDiameter(current: state.diameter, depth: succDepth)
                if let failed = try checkInvShared(ctx.invariants, on: succ, evaluator: &evaluator) {
                    budget = evaluator.budget
                    let trace = rebuildCheckpointTrace(endingAt: succIdx, nodes: state.nodes)
                    return .completed(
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
        budget = evaluator.budget
        return .completed(
            TLCResult(
                verdict: .ok,
                distinctStates: state.nodes.count,
                transitionsChecked: state.transitions,
                diameter: state.diameter
            )
        )
    }

    private static func rebuildCheckpointTrace(endingAt index: Int, nodes: [TLCCheckpoint.Node]) -> [TLAState] {
        var reversed: [TLAState] = []
        var cursor: Int? = index
        while let idx = cursor {
            reversed.append(nodes[idx].state)
            cursor = nodes[idx].parent
        }
        return reversed.reversed()
    }
}
