/// The verdict, statistics, and counterexample trace produced by ``TLCChecker``.
public struct TLCResult: Hashable, Sendable {
    public enum Verdict: Hashable, Sendable {
        case ok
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
}
