public import FormalSupport
public import TLACore

/// Explicit-state breadth-first safety model checker for TLA+ (Roadmap 0011).
///
/// Explores reachable states from `Init` via `Next`, checks every configured `INVARIANT` and
/// optional deadlock freedom, and reconstructs the shortest counterexample trace on failure.
/// Strictly iterative and bounded by ``Budget`` (ADR-0003).
public enum TLCChecker {
    private struct BFSNode {
        let state: TLAState
        let parent: Int?
        let depth: Int
    }

    private struct BFSConfig {
        let nextBody: Int
        let invariants: [(name: String, body: Int)]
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
        guard let initName = config.initName, let initDef = module.definitions[initName] else {
            throw .evalError("INIT operator `\(config.initName ?? "")` not found in module `\(module.name)`")
        }
        guard let nextName = config.nextName, let nextDef = module.definitions[nextName] else {
            throw .evalError("NEXT operator `\(config.nextName ?? "")` not found in module `\(module.name)`")
        }
        let constants = try resolveConstants(config.constants, budget: &budget)
        let invariants = try resolveInvariants(config.invariants, in: module)
        var evaluator = TLAEvaluator(module: module, constants: constants, budget: budget)

        let initStates = try evaluator.initialStates(predicate: initDef.body)
        budget = evaluator.budget

        var visited: [TLAState: Int] = [:]
        var nodes: [BFSNode] = []
        for state in initStates {
            do { try budget.checkStates(nodes.count + 1, operation: "TLCChecker.init") } catch { throw .limit(error) }
            visited[state] = nodes.count
            nodes.append(BFSNode(state: state, parent: nil, depth: 0))
            if let failed = try checkInvariants(invariants, on: state, evaluator: &evaluator) {
                budget = evaluator.budget
                return TLCResult(
                    verdict: .invariantViolated(name: failed, trace: [state]),
                    distinctStates: nodes.count,
                    transitionsChecked: 0,
                    diameter: 0
                )
            }
        }
        let bfsConfig = BFSConfig(nextBody: nextDef.body, invariants: invariants, checkDeadlock: config.checkDeadlock)
        return try runBFS(nodes: &nodes, visited: &visited, config: bfsConfig, evaluator: &evaluator, budget: &budget)
    }

    private static func runBFS(
        nodes: inout [BFSNode],
        visited: inout [TLAState: Int],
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
                let trace = reconstructTrace(endingAt: currentIdx, nodes: nodes)
                return TLCResult(
                    verdict: .deadlock(trace: trace),
                    distinctStates: nodes.count,
                    transitionsChecked: transitions,
                    diameter: diameter
                )
            }
            for succ in successors {
                transitions += 1
                if visited[succ] != nil { continue }
                do { try budget.checkStates(nodes.count + 1, operation: "TLCChecker.bfs") } catch {
                    throw .limit(error)
                }
                let succIdx = nodes.count
                let succDepth = current.depth + 1
                nodes.append(BFSNode(state: succ, parent: currentIdx, depth: succDepth))
                visited[succ] = succIdx
                diameter = maxDiameter(current: diameter, depth: succDepth)
                if let failed = try checkInvariants(config.invariants, on: succ, evaluator: &evaluator) {
                    budget = evaluator.budget
                    let trace = reconstructTrace(endingAt: succIdx, nodes: nodes)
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

    private static func resolveConstants(_ raw: [String: String], budget: inout Budget) throws(TLAError) -> [String:
        TLAValue]
    {
        var constants: [String: TLAValue] = [:]
        for (name, rawExpr) in raw {
            let cfgMod = try TLAParser.parse("---- MODULE _Cfg ----\n_V == \(rawExpr)\n====", budget: &budget)
            if let def = cfgMod.definitions["_V"] {
                var eval = TLAEvaluator(module: cfgMod, constants: [:], budget: budget)
                constants[name] = try eval.eval(def.body, state: [:])
                budget = eval.budget
            }
        }
        return constants
    }

    private static func resolveInvariants(_ names: [String], in module: TLAModule) throws(TLAError) -> [(
        name: String, body: Int
    )] {
        var out: [(String, Int)] = []
        for invName in names {
            guard let def = module.definitions[invName] else {
                throw .evalError("INVARIANT `\(invName)` not found in module `\(module.name)`")
            }
            out.append((invName, def.body))
        }
        return out
    }

    private static func checkInvariants(
        _ invariants: [(name: String, body: Int)],
        on state: TLAState,
        evaluator: inout TLAEvaluator
    ) throws(TLAError) -> String? {
        for inv in invariants {
            guard case .bool(let holds) = try evaluator.eval(inv.body, state: state.values) else {
                throw .evalError("invariant `\(inv.name)` did not evaluate to Bool")
            }
            if !holds { return inv.name }
        }
        return nil
    }

    private static func reconstructTrace(endingAt index: Int, nodes: [BFSNode]) -> [TLAState] {
        var reversed: [TLAState] = []
        var cursor: Int? = index
        var guardCount = 0
        while let idx = cursor, guardCount <= nodes.count {
            reversed.append(nodes[idx].state)
            cursor = nodes[idx].parent
            guardCount += 1
        }
        return reversed.reversed()
    }
}
