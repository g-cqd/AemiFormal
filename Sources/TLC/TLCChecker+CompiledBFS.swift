internal import FormalKernels
internal import FormalSupport
internal import TLACore

extension TLCChecker {
    struct DenseNode: Sendable {
        let slots: [TLAValue]
        let parent: Int?
        let depth: Int
    }

    struct CompiledBFSPlan: Sendable {
        let action: TLACompiledAction
        let invariants: [(name: String, program: TLABytecodeProgram)]
        let constraints: [(name: String, program: TLABytecodeProgram)]
        let checkDeadlock: Bool
    }

    /// Zero-dictionary, dense-slot sequential BFS using compiled `TLACompiledAction` and `TLABytecodeVM`.
    static func runCompiledBFS(
        initStates: [TLAState],
        plan: CompiledBFSPlan,
        vm: inout TLABytecodeVM,
        budget: inout Budget
    ) throws(TLAError) -> TLCResult {
        let varNames = plan.action.variableNames
        var visited = FingerprintSet(initialCapacity: 64)
        var nodes: [DenseNode] = []
        var fpScratch: [UInt8] = []
        fpScratch.reserveCapacity(varNames.count * 16)

        for state in initStates {
            let slots = packDense(state, variableNames: varNames)
            guard try checkDenseConstraints(plan.constraints, slots: slots, vm: &vm) else { continue }
            let fp = TLAState.fingerprint128(slots: slots, scratch: &fpScratch)
            guard visited.insert(fp) else { continue }
            do { try budget.checkStates(nodes.count + 1, operation: "TLCChecker.init") } catch { throw .limit(error) }
            nodes.append(DenseNode(slots: slots, parent: nil, depth: 0))
            if let failed = try checkDenseInvariants(plan.invariants, slots: slots, vm: &vm) {
                budget = vm.budget
                return TLCResult(
                    verdict: .invariantViolated(name: failed, trace: [state]),
                    distinctStates: nodes.count,
                    transitionsChecked: 0,
                    diameter: 0
                )
            }
        }

        var head = 0
        var transitions = 0
        var diameter = 0
        var succBuf: [[TLAValue]] = []
        succBuf.reserveCapacity(plan.action.disjuncts.count)

        while head < nodes.count {
            do { try budget.consumeSteps(operation: "TLCChecker.bfs") } catch { throw .limit(error) }
            let curIdx = head
            head += 1
            let current = nodes[curIdx]
            diameter = maxDiameter(current: diameter, depth: current.depth)

            try TLAActionVM.nextSlots(from: current.slots, action: plan.action, vm: &vm, into: &succBuf)
            if plan.checkDeadlock && succBuf.isEmpty {
                budget = vm.budget
                let trace = rebuildDenseTrace(endingAt: curIdx, nodes: nodes, variableNames: varNames)
                return TLCResult(
                    verdict: .deadlock(trace: trace),
                    distinctStates: nodes.count,
                    transitionsChecked: transitions,
                    diameter: diameter
                )
            }
            for succSlots in succBuf {
                if !plan.constraints.isEmpty {
                    guard try checkDenseConstraints(plan.constraints, slots: succSlots, vm: &vm) else { continue }
                }
                transitions += 1
                let fp = TLAState.fingerprint128(slots: succSlots, scratch: &fpScratch)
                guard visited.insert(fp) else { continue }
                do { try budget.checkStates(nodes.count + 1, operation: "TLCChecker.bfs") } catch {
                    throw .limit(error)
                }
                let succIdx = nodes.count
                let succDepth = current.depth + 1
                nodes.append(DenseNode(slots: succSlots, parent: curIdx, depth: succDepth))
                diameter = maxDiameter(current: diameter, depth: succDepth)
                if let failed = try checkDenseInvariants(plan.invariants, slots: succSlots, vm: &vm) {
                    budget = vm.budget
                    let trace = rebuildDenseTrace(endingAt: succIdx, nodes: nodes, variableNames: varNames)
                    return TLCResult(
                        verdict: .invariantViolated(name: failed, trace: trace),
                        distinctStates: nodes.count,
                        transitionsChecked: transitions,
                        diameter: diameter
                    )
                }
            }
        }
        budget = vm.budget
        return TLCResult(verdict: .ok, distinctStates: nodes.count, transitionsChecked: transitions, diameter: diameter)
    }

    static func packDense(_ state: TLAState, variableNames: [String]) -> [TLAValue] {
        var slots: [TLAValue] = []
        slots.reserveCapacity(variableNames.count)
        for name in variableNames {
            slots.append(state.values[name] ?? .bool(false))
        }
        return slots
    }

    static func checkDenseInvariants(
        _ invariants: [(name: String, program: TLABytecodeProgram)],
        slots: [TLAValue],
        vm: inout TLABytecodeVM
    ) throws(TLAError) -> String? {
        for inv in invariants {
            guard case .bool(let holds) = try vm.evaluateDense(inv.program, slots: slots) else {
                throw .evalError("invariant `\(inv.name)` did not evaluate to Bool")
            }
            if !holds { return inv.name }
        }
        return nil
    }

    static func checkDenseConstraints(
        _ constraints: [(name: String, program: TLABytecodeProgram)],
        slots: [TLAValue],
        vm: inout TLABytecodeVM
    ) throws(TLAError) -> Bool {
        for constraint in constraints {
            guard case .bool(let holds) = try vm.evaluateDense(constraint.program, slots: slots) else {
                throw .evalError("CONSTRAINT `\(constraint.name)` did not evaluate to Bool")
            }
            if !holds { return false }
        }
        return true
    }

    static func rebuildDenseTrace(
        endingAt index: Int,
        nodes: [DenseNode],
        variableNames: [String]
    ) -> [TLAState] {
        var rev: [TLAState] = []
        var cur: Int? = index
        var steps = 0
        while let idx = cur, steps <= nodes.count {
            rev.append(TLAState.fromSlots(nodes[idx].slots, variableNames: variableNames))
            cur = nodes[idx].parent
            steps += 1
        }
        return rev.reversed()
    }
}
