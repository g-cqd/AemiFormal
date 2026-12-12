public import FormalSupport

/// Errors raised by ``FormalPlugin`` dispatch (Roadmap 0027).
public enum FormalPluginError: Error, Equatable, Sendable {
    case unknownPlugin(String)
    case unsupportedArtifact(plugin: String, artifact: FormalArtifactKind)
    case executionFailed(String)
    case limitExceeded(LimitError)
}

/// Classification of a formal verification plugin.
public enum FormalPluginKind: String, Equatable, Sendable {
    case checker
    case solver
    case proofVerifier
    case translator
}

/// Artifact language accepted by a ``FormalPlugin``.
public enum FormalArtifactKind: String, Equatable, Sendable {
    case tlaModule
    case smt2Script
    case plusCal
    case tlapsProof
}

/// Input payload dispatched to a ``FormalPlugin``.
public struct FormalPluginRequest: Equatable, Sendable {
    public let artifactKind: FormalArtifactKind
    public let source: String
    public let options: [String: String]

    public init(artifactKind: FormalArtifactKind, source: String, options: [String: String] = [:]) {
        self.artifactKind = artifactKind
        self.source = source
        self.options = options
    }
}

/// Structured output returned by a ``FormalPlugin``.
public struct FormalPluginResponse: Equatable, Sendable {
    public enum Status: String, Equatable, Sendable {
        case ok
        case violated
        case incomplete
        case error
    }

    public let status: Status
    public let summary: String
    public let metrics: [String: Int]

    public init(status: Status, summary: String, metrics: [String: Int] = [:]) {
        self.status = status
        self.summary = summary
        self.metrics = metrics
    }
}

/// Uniform pluggable verification tool interface (Roadmap 0027).
public protocol FormalPlugin: Sendable {
    var id: String { get }
    var name: String { get }
    var kind: FormalPluginKind { get }
    var supportedArtifacts: Set<FormalArtifactKind> { get }

    func execute(_ request: FormalPluginRequest, budget: inout Budget) throws(FormalPluginError) -> FormalPluginResponse
}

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
