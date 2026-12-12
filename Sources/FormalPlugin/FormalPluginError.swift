public import FormalSupport

/// Errors raised by ``FormalPlugin`` dispatch (Roadmap 0027).
public enum FormalPluginError: Error, Equatable, Sendable {
    case unknownPlugin(String)
    case unsupportedArtifact(plugin: String, artifact: FormalArtifactKind)
    case executionFailed(String)
    case limitExceeded(LimitError)
}
