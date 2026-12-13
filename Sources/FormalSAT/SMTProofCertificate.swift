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
