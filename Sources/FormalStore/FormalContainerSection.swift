/// One named binary section inside a ``FormalContainer`` file (Roadmap 0041).
public struct FormalContainerSection: Equatable, Sendable {
    public let kind: UInt32
    public let name: String
    public let payload: [UInt8]

    public init(kind: UInt32, name: String, payload: [UInt8]) {
        self.kind = kind
        self.name = name
        self.payload = payload
    }
}
