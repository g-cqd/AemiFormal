/// Differential conformance comparison between a reference oracle (or corpus manifest) and `AemiFormal`.
public struct OracleComparison: Equatable, Sendable {
    public let passed: Bool
    public let isBuggyControl: Bool
    public let referenceVerdict: OracleVerdict
    public let candidateVerdict: OracleVerdict
    public let referenceDistinctStates: Int?
    public let candidateDistinctStates: Int?
    public let detail: String

    public init(
        passed: Bool,
        isBuggyControl: Bool,
        referenceVerdict: OracleVerdict,
        candidateVerdict: OracleVerdict,
        referenceDistinctStates: Int?,
        candidateDistinctStates: Int?,
        detail: String
    ) {
        self.passed = passed
        self.isBuggyControl = isBuggyControl
        self.referenceVerdict = referenceVerdict
        self.candidateVerdict = candidateVerdict
        self.referenceDistinctStates = referenceDistinctStates
        self.candidateDistinctStates = candidateDistinctStates
        self.detail = detail
    }

    /// Compares `candidate` against `reference`, respecting `.buggy.cfg` must-fail semantics.
    public static func compare(
        reference: OracleRunResult,
        candidate: OracleRunResult,
        isBuggyControl: Bool
    ) -> OracleComparison {
        if isBuggyControl {
            let ok = candidate.verdict.isViolation
            let detail =
                ok
                ? "buggy control failed as expected (\(candidate.verdict))"
                : "buggy control unexpectedly passed/diverged: \(candidate.verdict)"
            return OracleComparison(
                passed: ok,
                isBuggyControl: true,
                referenceVerdict: reference.verdict,
                candidateVerdict: candidate.verdict,
                referenceDistinctStates: reference.distinctStates,
                candidateDistinctStates: candidate.distinctStates,
                detail: detail
            )
        }
        let verdictsMatch = reference.verdict == candidate.verdict
        let statesMatch: Bool =
            if let refS = reference.distinctStates, let candS = candidate.distinctStates, reference.verdict == .ok {
                refS == candS
            } else {
                true
            }
        let ok = verdictsMatch && statesMatch
        let detail =
            ok
            ? "exact oracle match (\(candidate.verdict), states=\(candidate.distinctStates.map(String.init) ?? "n/a"))"
            : "mismatch: ref=\(reference.verdict)/\(reference.distinctStates.map(String.init) ?? "?") vs cand=\(candidate.verdict)/\(candidate.distinctStates.map(String.init) ?? "?")"
        return OracleComparison(
            passed: ok,
            isBuggyControl: false,
            referenceVerdict: reference.verdict,
            candidateVerdict: candidate.verdict,
            referenceDistinctStates: reference.distinctStates,
            candidateDistinctStates: candidate.distinctStates,
            detail: detail
        )
    }
}
