/// A typed error raised when any parser, evaluator, kernel check, or search reaches a configured bound.
public struct LimitError: Error, Hashable, Sendable, CustomStringConvertible {
    public let kind: LimitKind
    public let limit: Int
    public let operation: String

    public init(kind: LimitKind, limit: Int, operation: String) {
        self.kind = kind
        self.limit = limit
        self.operation = operation
    }

    public var description: String {
        "\(operation) exceeded \(kind.rawValue) limit (\(limit))"
    }
}
