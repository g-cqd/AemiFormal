/// Parameterized symmetric protocol specification lowered by ``SymbolicCountingAbstraction``
/// to verify safety properties for ALL process counts $N \ge 1$ simultaneously (Roadmap 0032).
public struct ParameterizedProtocol: Equatable, Sendable {
    public struct Transition: Equatable, Sendable {
        public let fromState: String
        public let toState: String
        /// Optional guard expression over counter variables `c_<State>` and `N`.
        public let guardExpr: String?

        public init(fromState: String, toState: String, guardExpr: String? = nil) {
            self.fromState = fromState
            self.toState = toState
            self.guardExpr = guardExpr
        }
    }

    public let name: String
    public let states: [String]
    public let initialState: String
    public let transitions: [Transition]
    /// Safety invariant over counter variables `c_<State>` and `N` (e.g. `c_Crit <= 1`).
    public let invariantExpr: String

    public init(
        name: String,
        states: [String],
        initialState: String,
        transitions: [Transition],
        invariantExpr: String
    ) {
        self.name = name
        self.states = states
        self.initialState = initialState
        self.transitions = transitions
        self.invariantExpr = invariantExpr
    }
}
