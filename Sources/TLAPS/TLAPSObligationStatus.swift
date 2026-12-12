/// Verification status of a single ``TLAPSObligation``.
public enum TLAPSObligationStatus: Equatable, Sendable {
    case proved
    case omitted
    case failed(counterexample: [String: String])
}
