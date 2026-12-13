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
