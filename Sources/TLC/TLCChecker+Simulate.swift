internal import FormalKernels
public import FormalSupport
public import TLACore

extension TLCChecker {
    /// Deterministic SplitMix64 PRNG for reproducible TLA+ random simulation (Roadmap 0019).
    private struct SplitMix64 {
        var state: UInt64

        mutating func next() -> UInt64 {
            state &+= 0x9E37_79B9_7F4A_7C15
            var z = state
            z = (z ^ (z >> 30)) &* 0xBF58_476D_1CE4_E5B9
            z = (z ^ (z >> 27)) &* 0x94D0_49BB_1331_11EB
            return z ^ (z >> 31)
        }
    }

    /// Runs deterministic randomized simulation (`traces` independent random walks up to `maxDepth`)
    /// to rapidly uncover deep invariant violations and deadlocks on large state spaces (Roadmap 0019).
    public static func simulate(
        module: TLAModule,
        config: TLAConfig,
        traces: Int = 200,
        maxDepth: Int = 100,
        seed: UInt64 = 0x5EED_A3F1,
        budget: inout Budget
    ) throws(TLAError) -> TLCResult {
        let (initBody, nextBody) = try resolveInitNext(in: module, config: config)
        let constants = try resolveConstantsShared(config.constants, in: module, budget: &budget)
        let invariants = try resolveInvariantsShared(config.invariants, in: module)
        let constraints = try resolveConstraintsShared(config.constraints, in: module)
        var eval = TLAEvaluator(module: module, constants: constants, budget: budget)

        let rawInits = try eval.initialStates(predicate: initBody)
        var initStates: [TLAState] = []
        for s in rawInits where try satisfiesConstraints(constraints, on: s, evaluator: &eval) {
            initStates.append(s)
        }
        guard !initStates.isEmpty else {
            budget = eval.budget
            return TLCResult(
                verdict: .boundedSafe(traces: max(1, traces), maxDepth: max(1, maxDepth)),
                distinctStates: 0,
                transitionsChecked: 0,
                diameter: 0
            )
        }

        var rng = SplitMix64(state: seed)
        var visited = FingerprintSet(initialCapacity: 64)
        var transitions = 0
        var maxReachedDepth = 0

        for _ in 0 ..< max(1, traces) {
            let startIdx = Int(rng.next() % UInt64(initStates.count))
            var current = initStates[startIdx]
            var trace = [current]
            _ = visited.insert(current.fingerprint128)

            if let failed = try checkInvShared(invariants, on: current, evaluator: &eval) {
                budget = eval.budget
                return TLCResult(
                    verdict: .invariantViolated(name: failed, trace: trace),
                    distinctStates: visited.count,
                    transitionsChecked: transitions,
                    diameter: maxReachedDepth
                )
            }

            for depth in 1 ... max(1, maxDepth) {
                do { try budget.consumeSteps(operation: "TLCChecker.simulate") } catch { throw .limit(error) }
                let allSuccs = try eval.nextStates(from: current, action: nextBody)
                var succs: [TLAState] = []
                for s in allSuccs where try satisfiesConstraints(constraints, on: s, evaluator: &eval) {
                    succs.append(s)
                }
                if succs.isEmpty {
                    if config.checkDeadlock {
                        budget = eval.budget
                        return TLCResult(
                            verdict: .deadlock(trace: trace),
                            distinctStates: visited.count,
                            transitionsChecked: transitions,
                            diameter: maxReachedDepth
                        )
                    }
                    break
                }
                let pick = Int(rng.next() % UInt64(succs.count))
                current = succs[pick]
                transitions += 1
                maxReachedDepth = maxDiameter(current: maxReachedDepth, depth: depth)
                _ = visited.insert(current.fingerprint128)
                trace.append(current)

                if let failed = try checkInvShared(invariants, on: current, evaluator: &eval) {
                    budget = eval.budget
                    return TLCResult(
                        verdict: .invariantViolated(name: failed, trace: trace),
                        distinctStates: visited.count,
                        transitionsChecked: transitions,
                        diameter: maxReachedDepth
                    )
                }
            }
        }
        budget = eval.budget
        return TLCResult(
            verdict: .boundedSafe(traces: max(1, traces), maxDepth: max(1, maxDepth)),
            distinctStates: visited.count,
            transitionsChecked: transitions,
            diameter: maxReachedDepth
        )
    }
}
