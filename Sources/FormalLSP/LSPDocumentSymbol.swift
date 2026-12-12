/// LSP document symbol entry returned by `textDocument/documentSymbol`.
public struct LSPDocumentSymbol: Codable, Equatable, Sendable {
    public let name: String
    public let detail: String?
    /// LSP SymbolKind (e.g. 12 = Function/Operator, 13 = Variable, 14 = Constant, 2 = Module).
    public let kind: Int
    public let range: LSPRange
    public let selectionRange: LSPRange

    public init(name: String, detail: String?, kind: Int, range: LSPRange, selectionRange: LSPRange) {
        self.name = name
        self.detail = detail
        self.kind = kind
        self.range = range
        self.selectionRange = selectionRange
    }
}
