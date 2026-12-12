public import FormalSupport
internal import TLACore
internal import TLC

/// Built-in explicit-state ``TLCChecker`` plugin.
public struct TLCPlugin: FormalPlugin {
    public let id = "aemiformal.tlc"
    public let name = "TLC Explicit-State Model Checker"
    public let kind: FormalPluginKind = .checker
    public let supportedArtifacts: Set<FormalArtifactKind> = [.tlaModule]

    public init() {}

    public func execute(
        _ request: FormalPluginRequest,
        budget: inout Budget
    ) throws(FormalPluginError) -> FormalPluginResponse {
        do {
            let module = try TLAParser.parse(request.source, budget: &budget)
            let rawInvs = request.options["invariants"]?.split(separator: ",") ?? []
            var invs: [String] = []
            for sub in rawInvs {
                var s = sub
                while s.first == " " { s = s.dropFirst() }
                while s.last == " " { s = s.dropLast() }
                if !s.isEmpty { invs.append(String(s)) }
            }
            let config = TLAConfig(
                initName: request.options["init"] ?? "Init",
                nextName: request.options["next"] ?? "Next",
                invariants: invs
            )
            let res = try TLCChecker.check(module: module, config: config, budget: &budget)
            let isOK = (res.verdict == TLCResult.Verdict.ok)
            return FormalPluginResponse(
                status: isOK ? .ok : .violated,
                summary: isOK ? "ok" : "violated",
                metrics: ["distinctStates": res.distinctStates, "transitions": res.transitionsChecked]
            )
        } catch {
            throw .executionFailed("\(error)")
        }
    }
}
