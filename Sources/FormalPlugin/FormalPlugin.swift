public import FormalSupport

/// Uniform pluggable verification tool interface (Roadmap 0027).
public protocol FormalPlugin: Sendable {
    var id: String { get }
    var name: String { get }
    var kind: FormalPluginKind { get }
    var supportedArtifacts: Set<FormalArtifactKind> { get }

    func execute(_ request: FormalPluginRequest, budget: inout Budget) throws(FormalPluginError) -> FormalPluginResponse
}
