public import FormalSupport
internal import TLAPS

/// Built-in ``TLAPSChecker`` structured proof obligation plugin.
public struct TLAPSPlugin: FormalPlugin {
    public let id = "aemiformal.tlaps"
    public let name = "TLAPS Proof Obligation Checker"
    public let kind: FormalPluginKind = .proofVerifier
    public let supportedArtifacts: Set<FormalArtifactKind> = [.tlapsProof]

    public init() {}

    public func execute(
        _ request: FormalPluginRequest,
        budget: inout Budget
    ) throws(FormalPluginError) -> FormalPluginResponse {
        do {
            let bits = Int(request.options["bits"] ?? "16") ?? 16
            let report = try TLAPSChecker.check(source: request.source, bitWidth: bits, budget: &budget)
            let status: FormalPluginResponse.Status =
                if report.failedCount > 0 {
                    .violated
                } else if report.omittedCount > 0 {
                    .incomplete
                } else {
                    .ok
                }
            return FormalPluginResponse(
                status: status,
                summary: "\(report.provedCount)/\(report.entries.count) proved",
                metrics: [
                    "proved": report.provedCount,
                    "omitted": report.omittedCount,
                    "failed": report.failedCount
                ]
            )
        } catch {
            throw .executionFailed("\(error)")
        }
    }
}
