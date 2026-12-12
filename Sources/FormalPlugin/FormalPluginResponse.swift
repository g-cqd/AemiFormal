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
