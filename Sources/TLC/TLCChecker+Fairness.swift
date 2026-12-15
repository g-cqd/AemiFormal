public import FormalSupport
public import TLACore

extension TLCChecker {
    /// A fairness constraint (`WF_vars(Action)` or `SF_vars(Action)`) for liveness model checking (Roadmap 0016).
    public struct FairnessConstraint: Hashable, Sendable {
        public enum Kind: Hashable, Sendable {
            /// Weak fairness (`WF`): an action continuously enabled across a cycle must eventually be taken.
            case weak
            /// Strong fairness (`SF`): an action enabled infinitely often in a cycle must eventually be taken.
            case strong
        }

        public let kind: Kind
        public let actionName: String

        public init(kind: Kind, actionName: String) {
            self.kind = kind
            self.actionName = actionName
        }
    }

    private struct FairGraph {
        var nodes: [LayerNode] = []
        var adjacency: [[Int]] = []
        var propHolds: [Bool] = []
        var transitions = 0
        var diameter = 0
    }

    private struct FairnessTables {
        var kinds: [FairnessConstraint.Kind]
        var enabled: [[Bool]]
        var taken: [[Set<Int>]]
    }

    /// Checks `<>propertyName` under weak (`WF`) and strong (`SF`) fairness constraints via iterative
    /// Emerson-Lei SCC pruning on top of ``TarjanSCC``.
    public static func checkEventually(
        module: TLAModule,
        config: TLAConfig,
        property propertyName: String,
        fairness: [FairnessConstraint],
        budget: inout Budget
    ) throws(TLAError) -> TLCResult {
        if fairness.isEmpty {
            return try checkEventually(module: module, config: config, property: propertyName, budget: &budget)
        }
        let (initBody, nextBody) = try resolveInitNext(in: module, config: config)
        guard let propDef = module.definitions[propertyName] else {
            throw .evalError("missing PROPERTY `\(propertyName)`")
        }
        var fairBodies: [(FairnessConstraint.Kind, Int)] = []
        for f in fairness {
            guard let def = module.definitions[f.actionName] else {
                throw .evalError("missing fairness action `\(f.actionName)`")
            }
            fairBodies.append((f.kind, def.body))
        }

        let constants = try resolveConstantsShared(config.constants, in: module, budget: &budget)
        let constraints = try resolveConstraintsShared(config.constraints, in: module)
        var eval = TLAEvaluator(module: module, constants: constants, budget: budget)
        let graph = try buildFairGraph(
            initBody: initBody,
            nextBody: nextBody,
            propBody: propDef.body,
            propertyName: propertyName,
            constraints: constraints,
            eval: &eval,
            budget: &budget
        )
        let tables = try computeFairnessTables(fairBodies: fairBodies, graph: graph, eval: &eval)
        budget = eval.budget
        return try pruneUnfairSCCs(
            propertyName: propertyName,
            graph: graph,
            tables: tables,
            budget: &budget
        )
    }

    private static func computeFairnessTables(
        fairBodies: [(FairnessConstraint.Kind, Int)],
        graph: FairGraph,
        eval: inout TLAEvaluator
    ) throws(TLAError) -> FairnessTables {
        let n = graph.nodes.count
        var enabled = [[Bool]](repeating: [Bool](repeating: false, count: n), count: fairBodies.count)
        var taken = [[Set<Int>]](repeating: [Set<Int>](repeating: [], count: n), count: fairBodies.count)
        for (fi, (_, actBody)) in fairBodies.enumerated() {
            for u in 0 ..< n where !graph.propHolds[u] {
                let succs = try eval.nextStates(from: graph.nodes[u].state, action: actBody)
                let nonStutter = succs.filter { $0 != graph.nodes[u].state }
                guard !nonStutter.isEmpty else { continue }
                enabled[fi][u] = true
                let nonStutterSet = Set(nonStutter)
                for v in graph.adjacency[u] where nonStutterSet.contains(graph.nodes[v].state) {
                    taken[fi][u].insert(v)
                }
            }
        }
        return FairnessTables(kinds: fairBodies.map(\.0), enabled: enabled, taken: taken)
    }

    private static func pruneUnfairSCCs(
        propertyName: String,
        graph: FairGraph,
        tables: FairnessTables,
        budget: inout Budget
    ) throws(TLAError) -> TLCResult {
        let n = graph.nodes.count
        var active = [Bool](repeating: false, count: n)
        var q: [Int] = []
        for idx in 0 ..< n where graph.nodes[idx].depth == 0 && !graph.propHolds[idx] {
            active[idx] = true
            q.append(idx)
        }
        var qHead = 0
        while qHead < q.count {
            let u = q[qHead]
            qHead += 1
            for v in graph.adjacency[u] where !graph.propHolds[v] && !active[v] {
                active[v] = true
                q.append(v)
            }
        }
        while true {
            do { try budget.consumeSteps(operation: "TLCChecker.fairnessPrune") } catch { throw .limit(error) }
            var subAdj = [[Int]](repeating: [], count: n)
            for u in 0 ..< n where active[u] {
                var nexts = graph.adjacency[u].filter { active[$0] }
                if graph.adjacency[u].isEmpty { nexts.append(u) }
                subAdj[u] = nexts
            }
            let sccs: [[Int]]
            do { sccs = try TarjanSCC.components(adjacency: subAdj, budget: &budget) } catch { throw .limit(error) }
            var changed = false
            for scc in sccs where TarjanSCC.isNonTrivial(scc, adjacency: subAdj) {
                if let pruned = unfairNodesToPrune(scc: scc, tables: tables) {
                    for u in pruned { active[u] = false }
                    changed = true
                    continue
                }
                if let entry = scc.min(by: { graph.nodes[$0].depth < graph.nodes[$1].depth }) {
                    let stem = rebuildLayerTrace(endingAt: entry, nodes: graph.nodes)
                    let cycle = scc.sorted().map { graph.nodes[$0].state }
                    return TLCResult(
                        verdict: .livenessViolated(name: propertyName, stem: stem, cycle: cycle),
                        distinctStates: n,
                        transitionsChecked: graph.transitions,
                        diameter: graph.diameter
                    )
                }
            }
            if !changed { break }
        }
        return TLCResult(
            verdict: .ok,
            distinctStates: n,
            transitionsChecked: graph.transitions,
            diameter: graph.diameter
        )
    }

    private static func unfairNodesToPrune(scc: [Int], tables: FairnessTables) -> [Int]? {
        let sccSet = Set(scc)
        for (fi, kind) in tables.kinds.enumerated() {
            let hasTakenEdge = scc.contains { u in tables.taken[fi][u].contains { sccSet.contains($0) } }
            if hasTakenEdge { continue }
            if kind == .weak {
                if scc.allSatisfy({ tables.enabled[fi][$0] }) { return scc }
            } else {
                let offending = scc.filter { tables.enabled[fi][$0] }
                if !offending.isEmpty { return offending }
            }
        }
        return nil
    }

    // swiftlint:disable:next function_parameter_count
    private static func buildFairGraph(
        initBody: Int,
        nextBody: Int,
        propBody: Int,
        propertyName: String,
        constraints: [(name: String, body: Int)],
        eval: inout TLAEvaluator,
        budget: inout Budget
    ) throws(TLAError) -> FairGraph {
        var stateToIndex: [TLAState: Int] = [:]
        var graph = FairGraph()

        func record(_ state: TLAState, parent: Int?, depth: Int) throws(TLAError) -> Int {
            if let existing = stateToIndex[state] { return existing }
            do { try budget.checkStates(graph.nodes.count + 1, operation: "TLCChecker.fairness") } catch {
                throw .limit(error)
            }
            let idx = graph.nodes.count
            stateToIndex[state] = idx
            graph.nodes.append(LayerNode(state: state, parent: parent, depth: depth))
            graph.adjacency.append([])
            guard case .bool(let ok) = try eval.eval(propBody, state: state.values) else {
                throw .evalError("PROPERTY `\(propertyName)` did not evaluate to Bool")
            }
            graph.propHolds.append(ok)
            return idx
        }

        for s in try eval.initialStates(predicate: initBody)
        where try satisfiesConstraints(constraints, on: s, evaluator: &eval) {
            _ = try record(s, parent: nil, depth: 0)
        }
        var head = 0
        while head < graph.nodes.count {
            do { try budget.consumeSteps(operation: "TLCChecker.fairnessBfs") } catch { throw .limit(error) }
            let cur = head
            head += 1
            graph.diameter = maxDiameter(current: graph.diameter, depth: graph.nodes[cur].depth)
            for succ in try eval.nextStates(from: graph.nodes[cur].state, action: nextBody)
            where try satisfiesConstraints(constraints, on: succ, evaluator: &eval) {
                graph.transitions += 1
                let succIdx = try record(succ, parent: cur, depth: graph.nodes[cur].depth + 1)
                graph.adjacency[cur].append(succIdx)
            }
        }
        return graph
    }
}
