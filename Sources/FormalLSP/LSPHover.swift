/// LSP hover payload returned by `textDocument/hover`.
public struct LSPHover: Codable, Equatable, Sendable {
    public let markdown: String
    public let range: LSPRange?

    public init(markdown: String, range: LSPRange? = nil) {
        self.markdown = markdown
        self.range = range
    }
}
