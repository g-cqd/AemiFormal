public import FormalSupport
internal import PlusCal

/// Built-in ``PlusCalTranslator`` plugin.
public struct PlusCalPlugin: FormalPlugin {
    public let id = "aemiformal.pluscal"
    public let name = "PlusCal-to-TLA+ Translator"
    public let kind: FormalPluginKind = .translator
    public let supportedArtifacts: Set<FormalArtifactKind> = [.plusCal]

    public init() {}

    public func execute(
        _ request: FormalPluginRequest,
        budget: inout Budget
    ) throws(FormalPluginError) -> FormalPluginResponse {
        do {
            let tla = try PlusCalTranslator.translateToTLA(request.source, budget: &budget)
            return FormalPluginResponse(status: .ok, summary: tla, metrics: ["outputBytes": tla.utf8.count])
        } catch {
            throw .executionFailed("\(error)")
        }
    }
}
