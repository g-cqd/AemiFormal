internal import FormalSAT
public import FormalSupport
public import TLACore

extension SymbolicChecker {
    struct CubeLiteral: Hashable {
        let variable: String
        let value: SymbolicValue
    }

    typealias Cube = [CubeLiteral]

    private struct Obligation {
        let cube: Cube
        let level: Int
        let trace: [[String: SymbolicValue]]
    }

    private struct IC3State {
        let spec: ResolvedSpec
        var frames: [Set<Cube>] = [[], []]
        var totalLemmas = 0
    }

    /// Iterative Property-Directed Reachability (IC3 / PDR) invariant prover (Roadmap 0030).
    /// Automatically learns strengthening inductive clauses to prove non-inductive invariants
    /// or discovers a genuine counterexample trace from `Init` to `~Inv`.
    public static func checkIC3(
        module: TLAModule,
        config: SymbolicConfig = SymbolicConfig(),
        budget: inout Budget
    ) throws(SymbolicError) -> SymbolicResult {
        let spec = try resolve(module: module, config: config, budget: &budget)
        for baseDepth in 0 ... 1 {
            switch try checkBase(spec: spec, depth: baseDepth, budget: &budget) {
                case .safe: break
                case .counterexample(let trace): return .counterexample(trace: trace, depth: baseDepth)
                case .overflowInconclusive:
                    return .inconclusive(
                        depth: baseDepth,
                        reason:
                            "signed \(config.bitWidth)-bit arithmetic overflows along reachable trace at depth \(baseDepth)"
                    )
            }
        }

        var state = IC3State(spec: spec)
        for k in 1 ... max(1, config.maxDepth) {
            do { try budget.consumeSteps(operation: "symbolic.ic3") } catch { throw .limitExceeded(error) }
            // Report #19 §4: if `k`-step reachability already overflows signed `bitWidth`, bail out
            // cleanly with `.inconclusive` instead of burning 10M SAT steps on wraparound cubes!
            if try checkBaseOverflowReachable(spec: spec, depth: k, budget: &budget) {
                return .inconclusive(
                    depth: k,
                    reason: "signed \(config.bitWidth)-bit arithmetic overflows along reachable trace at depth \(k)"
                )
            }
            while let badPred = try findBadPredecessor(spec: spec, frame: state.frames[k], budget: &budget) {
                // Report #19 §4: cap per-frame blocked cubes so bit-level IC3 cannot enumerate
                // thousands of wraparound integers (e.g. `x = 32767, 32766, ...`) until 10M steps!
                if state.frames[k].count >= 64 {
                    return .inconclusive(
                        depth: k,
                        reason: "IC3 exceeded per-frame cube budget (64) at depth \(k) without converging"
                    )
                }
                let root = Obligation(
                    cube: badPred.cube,
                    level: k,
                    trace: [badPred.predState, badPred.badState]
                )
                if let cex = try blockObligation(root, state: &state, budget: &budget) {
                    if try traceHasArithmeticOverflow(trace: cex, spec: spec, budget: &budget) {
                        return .inconclusive(
                            depth: cex.count - 1,
                            reason:
                                "signed \(config.bitWidth)-bit arithmetic overflows along IC3 counterexample trace"
                        )
                    }
                    return .counterexample(trace: cex, depth: cex.count - 1)
                }
            }
            state.frames.append([])
            if try propagateFrames(state: &state, maxLevel: k, budget: &budget) {
                if try checkStepOverflow(spec: spec, k: 1, frameClauses: state.frames[k], budget: &budget) {
                    return .inconclusive(
                        depth: k,
                        reason: "signed \(config.bitWidth)-bit arithmetic can overflow in IC3 inductive frame"
                    )
                }
                return .proved(method: .ic3, depth: k, lemmas: state.totalLemmas)
            }
        }
        return .inconclusive(depth: config.maxDepth, reason: "IC3 did not reach fixpoint within maxDepth")
    }

    private static func blockObligation(
        _ root: Obligation,
        state: inout IC3State,
        budget: inout Budget
    ) throws(SymbolicError) -> [[String: SymbolicValue]]? {
        var queue: [Obligation] = [root]
        while !queue.isEmpty {
            do { try budget.consumeSteps(operation: "symbolic.ic3") } catch { throw .limitExceeded(error) }
            var minIdx = 0
            for idx in 1 ..< queue.count where queue[idx].level < queue[minIdx].level { minIdx = idx }
            let ob = queue.remove(at: minIdx)
            if ob.level == 0 { return ob.trace }
            if state.frames[ob.level].contains(ob.cube) { continue }

            let pred = try checkRelativeInductive(
                cube: ob.cube,
                prevLevel: ob.level - 1,
                prevClauses: state.frames[ob.level - 1],
                spec: state.spec,
                budget: &budget
            )
            if let predState = pred {
                var extendedTrace = [predState]
                extendedTrace.append(contentsOf: ob.trace)
                let predCube = cubeFromState(predState, variables: state.spec.module.variables)
                queue.append(Obligation(cube: predCube, level: ob.level - 1, trace: extendedTrace))
                queue.append(ob)
            } else {
                let generalized = try generalizeCube(
                    cube: ob.cube,
                    prevLevel: ob.level - 1,
                    prevClauses: state.frames[ob.level - 1],
                    spec: state.spec,
                    budget: &budget
                )
                for j in 1 ... ob.level where state.frames[j].insert(generalized).inserted && j == ob.level {
                    state.totalLemmas += 1
                }
            }
        }
        return nil
    }

    private static func generalizeCube(
        cube: Cube,
        prevLevel: Int,
        prevClauses: Set<Cube>,
        spec: ResolvedSpec,
        budget: inout Budget
    ) throws(SymbolicError) -> Cube {
        var current = cube
        var idx = 0
        while idx < current.count && current.count > 1 {
            var candidate = current
            candidate.remove(at: idx)
            if try !intersectsInit(cube: candidate, spec: spec, budget: &budget),
                try checkRelativeInductive(
                    cube: candidate,
                    prevLevel: prevLevel,
                    prevClauses: prevClauses,
                    spec: spec,
                    budget: &budget
                )
                    == nil
            {
                current = candidate
            } else {
                idx += 1
            }
        }
        return current
    }

    private static func propagateFrames(
        state: inout IC3State,
        maxLevel: Int,
        budget: inout Budget
    ) throws(SymbolicError) -> Bool {
        for i in 1 ... maxLevel {
            var allPropagated = true
            for cube in state.frames[i] {
                if state.frames[i + 1].contains(cube) { continue }
                let pred = try checkRelativeInductive(
                    cube: cube,
                    prevLevel: i,
                    prevClauses: state.frames[i],
                    spec: state.spec,
                    budget: &budget
                )
                if pred == nil {
                    state.frames[i + 1].insert(cube)
                } else {
                    allPropagated = false
                }
            }
            if allPropagated { return true }
        }
        return false
    }
}
