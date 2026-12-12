public import FormalSupport

/// Deterministic registry mapping plugin IDs to ``FormalPlugin`` implementations.
public struct FormalPluginRegistry: Sendable {
    private var plugins: [String: any FormalPlugin] = [:]

    public init() {}

    /// Creates a registry pre-populated with all built-in AemiFormal verification plugins.
    public static func standard() -> FormalPluginRegistry {
        var reg = FormalPluginRegistry()
        reg.register(FormalSATPlugin())
        reg.register(TLCPlugin())
        reg.register(SymbolicPlugin())
        reg.register(PlusCalPlugin())
        reg.register(TLAPSPlugin())
        return reg
    }

    public mutating func register(_ plugin: any FormalPlugin) {
        plugins[plugin.id] = plugin
    }

    public var registeredIDs: [String] { plugins.keys.sorted() }

    public func plugin(id: String) -> (any FormalPlugin)? {
        plugins[id]
    }

    public func execute(
        pluginID: String,
        request: FormalPluginRequest,
        budget: inout Budget
    ) throws(FormalPluginError) -> FormalPluginResponse {
        guard let plugin = plugins[pluginID] else { throw .unknownPlugin(pluginID) }
        guard plugin.supportedArtifacts.contains(request.artifactKind) else {
            throw .unsupportedArtifact(plugin: pluginID, artifact: request.artifactKind)
        }
        return try plugin.execute(request, budget: &budget)
    }
}
