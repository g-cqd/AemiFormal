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
