/// Verdict, optional counterexample model (when `sat`), and optional RUP-checked UNSAT certificate (when `unsat`).
public struct SMTCertifiedResult: Equatable, Sendable {
    public let result: SMTCheckResult
    public let model: [String: SMTModelValue]
    public let certificate: SMTProofCertificate?

    public init(
        result: SMTCheckResult,
        model: [String: SMTModelValue],
        certificate: SMTProofCertificate?
    ) {
        self.result = result
        self.model = model
        self.certificate = certificate
    }
}

/// Honest non-vacuous verdict for proving `premises => conclusion` with independent RUP certification.
public enum SMTImplicationVerdict: Equatable, Sendable {
    /// `premises` is satisfiable and `premises /\ (not conclusion)` is UNSAT with a RUP-verified certificate.
    case proved(certificate: SMTProofCertificate)
    /// `premises` itself is contradictory (UNSAT), so the implication would only hold vacuously.
    case vacuous(certificate: SMTProofCertificate)
    /// Concrete counterexample model satisfying `premises /\ (not conclusion)`.
    case refuted(model: [String: SMTModelValue])
}
