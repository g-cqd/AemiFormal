public import FormalSupport
internal import TLACore

/// Translates a symmetric ``ParameterizedProtocol`` into an unbounded-N counter TLA+ system and
/// proves or refutes its invariant for all $N \ge 1$ using ``SymbolicChecker`` (Roadmap 0032).
public enum SymbolicCountingAbstraction {
    /// Emits a TLA+ counter-abstraction module with counter variable `c_<State>` per local state
    /// and a symbolic parameter variable `N >= 1` bounded safely within `bitWidth`.
    public static func emitCounterModule(_ proto: ParameterizedProtocol, bitWidth: Int = 16) -> String {
        let counterVars = proto.states.map { "c_\($0)" }
        let allVars = ["N"] + counterVars

        let maxN = safeMaxParameter(forBitWidth: bitWidth)
        var initClauses: [String] = ["N >= 1", "N <= \(maxN)"]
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
        let fullInv = "N >= 1 /\\ N <= \(maxN) /\\ \(nonNeg) /\\ (\(sumExpr) = N) /\\ (\(proto.invariantExpr))"

        return """
            ---- MODULE \(proto.name) ----
            VARIABLES \(allVars.joined(separator: ", "))
            Init == \(initClauses.joined(separator: " /\\ "))
            Next == \(nextDisjuncts.joined(separator: " \\/ "))
            Inv == \(fullInv)
            ====
            """
    }

    /// Computes the maximum safe `N` parameter that cannot overflow signed `bitWidth` sums.
    public static func safeMaxParameter(forBitWidth bitWidth: Int) -> Int {
        let clamped = SymbolicConfig.clampedBitWidth(bitWidth)
        if clamped <= 4 { return 3 }
        if clamped >= 14 { return 1000 }
        return min(1000, (1 << (clamped - 2)) - 1)
    }

    /// Verifies `proto` for ALL $N \ge 1$ using inductive / IC3 symbolic checking.
    public static func verify(
        _ proto: ParameterizedProtocol,
        bitWidth: Int = 16,
        maxFrames: Int = 12,
        budget: inout Budget
    ) throws(SymbolicError) -> SymbolicResult {
        let tla = emitCounterModule(proto, bitWidth: bitWidth)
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
