public import FormalSupport
public import TLACore

extension TLCChecker {
    private struct StateGraph {
        var nodes: [LayerNode] = []
        var adjacency: [[Int]] = []
        var propHolds: [Bool] = []
        var transitions = 0
        var diameter = 0
    }

    /// Checks a liveness property `<>propertyName` (via iterative ``TarjanSCC``) or a box-action
    /// property `[][Action]_vars` over every reachable transition.
    public static func checkEventually(
        module: TLAModule,
        config: TLAConfig,
        property propertyName: String,
        budget: inout Budget
    ) throws(TLAError) -> TLCResult {
        let (initBody, nextBody) = try resolveInitNext(in: module, config: config)
        guard let propDef = module.definitions[propertyName] else {
            throw .evalError("missing PROPERTY `\(propertyName)`")
        }
        if case .boxAction(let actionBody, _) = module.exprs[propDef.body] {
            return try checkBoxActionProperty(
                name: propertyName,
                bodies: (initBody, nextBody, actionBody),
                module: module,
                config: config,
                budget: &budget
            )
        }
        let graph = try buildLivenessGraph(
            propertyName: propertyName,
            bodies: (initBody, nextBody, propDef.body),
            module: module,
            config: config,
            budget: &budget
        )
        var badAdj = [[Int]](repeating: [], count: graph.nodes.count)
        for u in 0 ..< graph.nodes.count where !graph.propHolds[u] {
            badAdj[u] = graph.adjacency[u].filter { !graph.propHolds[$0] }
        }
        let sccs: [[Int]]
        do { sccs = try TarjanSCC.components(adjacency: badAdj, budget: &budget) } catch { throw .limit(error) }
        for scc in sccs where TarjanSCC.isNonTrivial(scc, adjacency: badAdj) {
            if let entry = scc.min(by: { graph.nodes[$0].depth < graph.nodes[$1].depth }) {
                let stem = rebuildLayerTrace(endingAt: entry, nodes: graph.nodes)
                let cycle = scc.sorted().map { graph.nodes[$0].state }
                return TLCResult(
                    verdict: .livenessViolated(name: propertyName, stem: stem, cycle: cycle),
                    distinctStates: graph.nodes.count,
                    transitionsChecked: graph.transitions,
                    diameter: graph.diameter
                )
            }
        }
        return TLCResult(
            verdict: .ok,
            distinctStates: graph.nodes.count,
            transitionsChecked: graph.transitions,
            diameter: graph.diameter
        )
    }

    private static func buildLivenessGraph(
        propertyName: String,
        bodies: (initBody: Int, nextBody: Int, propBody: Int),
        module: TLAModule,
        config: TLAConfig,
        budget: inout Budget
    ) throws(TLAError) -> StateGraph {
        let constants = try resolveConstantsShared(config.constants, budget: &budget)
        var eval = TLAEvaluator(module: module, constants: constants, budget: budget)
        var stateToIndex: [TLAState: Int] = [:]
        var graph = StateGraph()

        func record(_ state: TLAState, parent: Int?, depth: Int) throws(TLAError) -> Int {
            if let existing = stateToIndex[state] { return existing }
            do { try budget.checkStates(graph.nodes.count + 1, operation: "TLCChecker.liveness") } catch {
                throw .limit(error)
            }
            let idx = graph.nodes.count
            stateToIndex[state] = idx
            graph.nodes.append(LayerNode(state: state, parent: parent, depth: depth))
            graph.adjacency.append([])
            guard case .bool(let ok) = try eval.eval(bodies.propBody, state: state.values) else {
                throw .evalError("PROPERTY `\(propertyName)` did not evaluate to Bool")
            }
            graph.propHolds.append(ok)
            return idx
        }

        for s in try eval.initialStates(predicate: bodies.initBody) { _ = try record(s, parent: nil, depth: 0) }
        var head = 0
        while head < graph.nodes.count {
            do { try budget.consumeSteps(operation: "TLCChecker.livenessBfs") } catch { throw .limit(error) }
            let cur = head
            head += 1
            graph.diameter = maxDiameter(current: graph.diameter, depth: graph.nodes[cur].depth)
            for succ in try eval.nextStates(from: graph.nodes[cur].state, action: bodies.nextBody) {
                graph.transitions += 1
                let succIdx = try record(succ, parent: cur, depth: graph.nodes[cur].depth + 1)
                graph.adjacency[cur].append(succIdx)
            }
        }
        budget = eval.budget
        return graph
    }

    private static func checkBoxActionProperty(
        name: String,
        bodies: (initBody: Int, nextBody: Int, actionBody: Int),
        module: TLAModule,
        config: TLAConfig,
        budget: inout Budget
    ) throws(TLAError) -> TLCResult {
        let constants = try resolveConstantsShared(config.constants, budget: &budget)
        var eval = TLAEvaluator(module: module, constants: constants, budget: budget)
        var visited: Set<TLAState> = []
        var nodes: [LayerNode] = []
        for s in try eval.initialStates(predicate: bodies.initBody) where visited.insert(s).inserted {
            do { try budget.checkStates(nodes.count + 1, operation: "TLCChecker.boxAction") } catch {
                throw .limit(error)
            }
            nodes.append(LayerNode(state: s, parent: nil, depth: 0))
        }
        var head = 0
        var transitions = 0
        var diameter = 0
        while head < nodes.count {
            do { try budget.consumeSteps(operation: "TLCChecker.boxAction") } catch { throw .limit(error) }
            let cur = head
            head += 1
            diameter = maxDiameter(current: diameter, depth: nodes[cur].depth)
            for succ in try eval.nextStates(from: nodes[cur].state, action: bodies.nextBody) {
                transitions += 1
                guard
                    case .bool(let ok) = try eval.eval(
                        bodies.actionBody,
                        state: nodes[cur].state.values,
                        nextState: succ.values
                    )
                else {
                    throw .evalError("box-action property `\(name)` did not evaluate to Bool")
                }
                if !ok {
                    budget = eval.budget
                    let trace = rebuildLayerTrace(endingAt: cur, nodes: nodes) + [succ]
                    return TLCResult(
                        verdict: .invariantViolated(name: name, trace: trace),
                        distinctStates: nodes.count,
                        transitionsChecked: transitions,
                        diameter: diameter
                    )
                }
                if visited.insert(succ).inserted {
                    do { try budget.checkStates(nodes.count + 1, operation: "TLCChecker.boxAction") } catch {
                        throw .limit(error)
                    }
                    nodes.append(LayerNode(state: succ, parent: cur, depth: nodes[cur].depth + 1))
                }
            }
        }
        budget = eval.budget
        return TLCResult(verdict: .ok, distinctStates: nodes.count, transitionsChecked: transitions, diameter: diameter)
    }
}
