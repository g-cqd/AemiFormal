/// Zero-based LSP position (`line`, `character`).
public struct LSPPosition: Codable, Equatable, Sendable {
    public let line: Int
    public let character: Int

    public init(line: Int, character: Int) {
        self.line = line
        self.character = character
    }
}

/// Zero-based LSP range.
public struct LSPRange: Codable, Equatable, Sendable {
    public let start: LSPPosition
    public let end: LSPPosition

    public init(start: LSPPosition, end: LSPPosition) {
        self.start = start
        self.end = end
    }
}

/// LSP diagnostic published for an open TLA+, PlusCal, TLAPS, or SMT-LIB 2 document.
public struct LSPDiagnostic: Codable, Equatable, Sendable {
    public let range: LSPRange
    /// 1 = Error, 2 = Warning, 3 = Information, 4 = Hint.
    public let severity: Int
    public let source: String
    public let message: String

    public init(range: LSPRange, severity: Int, source: String, message: String) {
        self.range = range
        self.severity = severity
        self.source = source
        self.message = message
    }
}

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

/// LSP hover payload returned by `textDocument/hover`.
public struct LSPHover: Codable, Equatable, Sendable {
    public let markdown: String
    public let range: LSPRange?

    public init(markdown: String, range: LSPRange? = nil) {
        self.markdown = markdown
        self.range = range
    }
}
