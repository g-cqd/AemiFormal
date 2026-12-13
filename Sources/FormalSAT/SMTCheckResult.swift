/// Result of a single `(check-sat)` query in an SMT-LIB2 script.
public enum SMTCheckResult: String, Equatable, Sendable {
    case sat
    case unsat
}

/// Independently RUP-verified UNSAT proof certificate produced by ``SMTSolver/checkCertified(source:budget:)``.
///
/// Removes the CDCL SAT search engine from the Trusted Computing Base by checking the derived
/// proof trace against the verbatim Tseitin CNF clauses using ``RUPChecker``.
public struct SMTProofCertificate: Equatable, Sendable {
    public let originalClauseCount: Int
    public let proofStepCount: Int
    public let verifiedByRUP: Bool
    public let rupProof: [[SATLiteral]]

    public init(
        originalClauseCount: Int,
        proofStepCount: Int,
        verifiedByRUP: Bool,
        rupProof: [[SATLiteral]]
    ) {
        self.originalClauseCount = originalClauseCount
        self.proofStepCount = proofStepCount
        self.verifiedByRUP = verifiedByRUP
        self.rupProof = rupProof
    }
}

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
