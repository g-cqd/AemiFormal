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
