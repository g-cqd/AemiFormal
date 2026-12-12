public import FormalSupport

/// One flat node slot in a ``SyntaxTape`` (Roadmap 0039 + 0005, zero heap pointers).
public struct TapeSlot: Equatable, Sendable {
    public enum Kind: UInt16, Equatable, Sendable {
        case root
        case number
        case ident
        case op
        case binary
        case group
        case list
        case error
    }

    public let kind: Kind
    public let range: ByteRange
    public let text: String
    public let firstChild: Int32
    public let childCount: Int32

    public init(kind: Kind, range: ByteRange, text: String = "", firstChild: Int32 = -1, childCount: Int32 = 0) {
        self.kind = kind
        self.range = range
        self.text = text
        self.firstChild = firstChild
        self.childCount = childCount
    }
}
