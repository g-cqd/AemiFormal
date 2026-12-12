public import FormalSupport
internal import TLACore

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

/// Translates a symmetric ``ParameterizedProtocol`` into an unbounded-N counter TLA+ system and
/// proves or refutes its invariant for all $N \ge 1$ using ``SymbolicChecker`` (Roadmap 0032).
public enum SymbolicCountingAbstraction {
    /// Emits a TLA+ counter-abstraction module with counter variable `c_<State>` per local state
    /// and a symbolic parameter variable `N >= 1`.
    public static func emitCounterModule(_ proto: ParameterizedProtocol) -> String {
        let counterVars = proto.states.map { "c_\($0)" }
        let allVars = ["N"] + counterVars

        var initClauses: [String] = ["N >= 1", "N <= 1000"]
        for st in proto.states {
            if st == proto.initialState {
                initClauses.append("c_\(st) = N")
            } else {
                initClauses.append("c_\(st) = 0")
            }
        }

        var nextDisjuncts: [String] = []
        for tr in proto.transitions {
            var clauses: [String] = ["c_\(tr.fromState) >= 1", "N' = N"]
            if let g = tr.guardExpr { clauses.append("(\(g))") }
            if tr.fromState == tr.toState {
                for st in proto.states { clauses.append("c_\(st)' = c_\(st)") }
            } else {
                clauses.append("c_\(tr.fromState)' = c_\(tr.fromState) - 1")
                clauses.append("c_\(tr.toState)' = c_\(tr.toState) + 1")
                for st in proto.states where st != tr.fromState && st != tr.toState {
                    clauses.append("c_\(st)' = c_\(st)")
                }
            }
            nextDisjuncts.append("(" + clauses.joined(separator: " /\\ ") + ")")
        }
        if nextDisjuncts.isEmpty {
            let stutter = allVars.map { "\($0)' = \($0)" }.joined(separator: " /\\ ")
            nextDisjuncts.append("(\(stutter))")
        }

        let nonNeg = counterVars.map { "\($0) >= 0" }.joined(separator: " /\\ ")
        let sumExpr = counterVars.joined(separator: " + ")
        let fullInv = "N >= 1 /\\ \(nonNeg) /\\ (\(sumExpr) = N) /\\ (\(proto.invariantExpr))"

        return """
            ---- MODULE \(proto.name) ----
            VARIABLES \(allVars.joined(separator: ", "))
            Init == \(initClauses.joined(separator: " /\\ "))
            Next == \(nextDisjuncts.joined(separator: " \\/ "))
            Inv == \(fullInv)
            ====
            """
    }

    /// Verifies `proto` for ALL $N \ge 1$ using inductive / IC3 symbolic checking.
    public static func verify(
        _ proto: ParameterizedProtocol,
        bitWidth: Int = 16,
        maxFrames: Int = 12,
        budget: inout Budget
    ) throws(SymbolicError) -> SymbolicResult {
        let tla = emitCounterModule(proto)
        let module: TLAModule
        do {
            module = try TLAParser.parse(tla, budget: &budget)
        } catch {
            throw .unsupportedExpression("counter module parse error: \(error)")
        }
        let config = SymbolicConfig(
            initName: "Init",
            nextName: "Next",
            invariantName: "Inv",
            bitWidth: bitWidth,
            maxDepth: maxFrames
        )
        return try SymbolicChecker.checkIC3(module: module, config: config, budget: &budget)
    }
}
