/// Verification verdict returned by ``SymbolicChecker``.
public enum SymbolicResult: Equatable, Sendable {
    public enum ProofMethod: String, Equatable, Sendable {
        case inductive
        case kInduction
        case ic3
    }

    /// Invariant proved for all reachable states (unbounded).
    case proved(method: ProofMethod, depth: Int, lemmas: Int)
    /// Bounded Model Checking found no counterexample up to `depth`.
    case boundedSafe(depth: Int)
    /// Concrete counterexample trace violating the invariant at the final state.
    case counterexample(trace: [[String: SymbolicValue]], depth: Int)
    /// Check did not prove the invariant within the configured depth / method.
    case inconclusive(depth: Int, reason: String)
}
