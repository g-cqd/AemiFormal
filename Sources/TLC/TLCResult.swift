/// The verdict, statistics, and counterexample trace produced by ``TLCChecker`` (Roadmap 0014).
public struct TLCResult: Hashable, Sendable {
    public enum Verdict: Hashable, Sendable {
        case ok
        /// Randomized/bounded simulation completed without finding an error, NOT an exhaustive proof (H6).
        case boundedSafe(traces: Int, maxDepth: Int)
        case invariantViolated(name: String, trace: [TLAState])
        case deadlock(trace: [TLAState])
        /// Liveness property `<>P` violated: a reachable cycle exists where `P` never holds.
        case livenessViolated(name: String, stem: [TLAState], cycle: [TLAState])
    }

    public let verdict: Verdict
    public let distinctStates: Int
    public let transitionsChecked: Int
    public let diameter: Int

    public init(verdict: Verdict, distinctStates: Int, transitionsChecked: Int, diameter: Int) {
        self.verdict = verdict
        self.distinctStates = distinctStates
        self.transitionsChecked = transitionsChecked
        self.diameter = diameter
    }

    /// Renders a human-readable TLA+ counterexample report (numbered state steps, or summary when `ok`).
    public func renderTLA() -> String {
        switch verdict {
            case .ok:
                return "Model checking completed. No error has been found.\n"
                    + "\(distinctStates) distinct states found, \(transitionsChecked) transitions checked, diameter \(diameter)."
            case .boundedSafe(let traces, let maxDepth):
                return
                    "BOUNDED SIMULATION COMPLETE (\(traces) traces, max depth \(maxDepth)) — NOT an exhaustive proof.\n"
                    + "\(distinctStates) distinct states sampled, \(transitionsChecked) transitions checked, max depth \(diameter)."
            case .invariantViolated(let name, let trace):
                return formatTrace(header: "Invariant \(name) is violated.", states: trace)
            case .deadlock(let trace):
                return formatTrace(header: "Deadlock reached.", states: trace)
            case .livenessViolated(let name, let stem, let cycle):
                var lines = ["Temporal property \(name) is violated (lasso counterexample)."]
                for (i, state) in stem.enumerated() {
                    lines.append("State \(i + 1) (stem): \(state)")
                }
                for (i, state) in cycle.enumerated() {
                    lines.append("State \(stem.count + i + 1) (cycle): \(state)")
                }
                return lines.joined(separator: "\n")
        }
    }

    /// Renders a deterministic, machine-readable JSON report including full counterexample traces.
    public func renderJSON() -> String {
        let stats =
            "\"distinctStates\":\(distinctStates),\"transitionsChecked\":\(transitionsChecked),\"diameter\":\(diameter)"
        switch verdict {
            case .ok:
                return "{\"verdict\":\"ok\",\(stats)}"
            case .boundedSafe(let traces, let maxDepth):
                return "{\"verdict\":\"boundedSafe\",\"traces\":\(traces),\"maxDepth\":\(maxDepth),\(stats)}"
            case .invariantViolated(let name, let trace):
                return
                    "{\"verdict\":\"invariantViolated\",\"invariant\":\"\(escapeJSON(name))\",\"trace\":\(renderTraceJSON(trace)),\(stats)}"
            case .deadlock(let trace):
                return "{\"verdict\":\"deadlock\",\"trace\":\(renderTraceJSON(trace)),\(stats)}"
            case .livenessViolated(let name, let stem, let cycle):
                return
                    "{\"verdict\":\"livenessViolated\",\"property\":\"\(escapeJSON(name))\",\"stem\":\(renderTraceJSON(stem)),\"cycle\":\(renderTraceJSON(cycle)),\(stats)}"
        }
    }

    private func formatTrace(header: String, states: [TLAState]) -> String {
        var lines = [header]
        for (idx, state) in states.enumerated() {
            lines.append("State \(idx + 1): \(state)")
        }
        return lines.joined(separator: "\n")
    }

    private func renderTraceJSON(_ states: [TLAState]) -> String {
        let items = states.map { state -> String in
            let fields = state.values.keys.sorted()
                .compactMap { key -> String? in
                    guard let val = state.values[key] else { return nil }
                    return "\"\(escapeJSON(key))\":\"\(escapeJSON("\(val)"))\""
                }
            return "{\(fields.joined(separator: ","))}"
        }
        return "[\(items.joined(separator: ","))]"
    }

    private func escapeJSON(_ text: String) -> String {
        text.replacing("\\", with: "\\\\").replacing("\"", with: "\\\"").replacing("\n", with: "\\n")
    }
}
