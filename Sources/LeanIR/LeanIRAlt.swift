/// Case alternative in a `case x of ...` branch.
public struct LeanIRAlt: Equatable, Sendable {
    public let tag: UInt8
    public let body: Int

    public init(tag: UInt8, body: Int) {
        self.tag = tag
        self.body = body
    }
}
