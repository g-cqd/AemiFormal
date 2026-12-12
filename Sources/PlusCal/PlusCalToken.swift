/// Token produced by ``PlusCalLexer``.
public struct PlusCalToken: Equatable, Sendable {
    public enum Kind: Equatable, Sendable {
        case ident(String)
        case symbol(String)
        case string(String)
        case number(String)
        case eof
    }

    public let kind: Kind
    public let text: String
    public let offset: Int
}
