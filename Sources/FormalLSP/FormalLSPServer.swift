internal import FormalSAT
internal import FormalSupport
public import Foundation
internal import PlusCal
internal import TLACore
internal import TLAPS

/// Stateful LSP engine providing live diagnostics, document symbols, and hover for `.tla`,
/// PlusCal, TLAPS, and `.smt2` documents (Roadmap 0028).
public struct FormalLSPServer: Sendable {
    public struct DocumentAnalysis: Equatable, Sendable {
        public let uri: String
        public let diagnostics: [LSPDiagnostic]
        public let symbols: [LSPDocumentSymbol]
        public let hoverTable: [String: String]
    }

    private var documents: [String: String] = [:]
    private var analyses: [String: DocumentAnalysis] = [:]

    public init() {}

    /// Opens or updates a document and immediately computes diagnostics, symbols, and hover info.
    @discardableResult
    public mutating func updateDocument(uri: String, text: String) -> DocumentAnalysis {
        documents[uri] = text
        let analysis = Self.analyze(uri: uri, text: text)
        analyses[uri] = analysis
        return analysis
    }

    /// Closes an open document.
    public mutating func closeDocument(uri: String) {
        documents.removeValue(forKey: uri)
        analyses.removeValue(forKey: uri)
    }

    /// Returns cached document symbols for `uri`.
    public func documentSymbols(uri: String) -> [LSPDocumentSymbol] {
        analyses[uri]?.symbols ?? []
    }

    /// Resolves hover Markdown for the identifier at `position` in `uri`.
    public func hover(uri: String, position: LSPPosition) -> LSPHover? {
        guard let text = documents[uri], let analysis = analyses[uri] else { return nil }
        guard let word = Self.identifierAt(position: position, in: text) else { return nil }
        guard let md = analysis.hoverTable[word] else { return nil }
        return LSPHover(markdown: md)
    }

    /// Dispatches a JSON-RPC 2.0 request/notification object and returns any outgoing messages
    /// (responses and/or `textDocument/publishDiagnostics` notifications) encoded as UTF-8 JSON.
    public mutating func handleJSONRPC(_ payload: Data) -> [Data] {
        guard let obj = (try? JSONSerialization.jsonObject(with: payload)) as? [String: Any],
            let method = obj["method"] as? String
        else { return [] }
        let id = obj["id"]
        let params = obj["params"] as? [String: Any] ?? [:]

        switch method {
            case "initialize":
                return [
                    Self.jsonResponse(
                        id: id,
                        result: [
                            "capabilities": [
                                "textDocumentSync": 1,
                                "documentSymbolProvider": true,
                                "hoverProvider": true
                            ],
                            "serverInfo": ["name": "aemiformal-lsp", "version": "0.4.0"]
                        ]
                    )
                ]
            case "shutdown":
                return [Self.jsonResponse(id: id, result: NSNull())]
            case "textDocument/didOpen":
                guard let td = params["textDocument"] as? [String: Any],
                    let uri = td["uri"] as? String,
                    let text = td["text"] as? String
                else { return [] }
                let analysis = updateDocument(uri: uri, text: text)
                return [Self.diagnosticsNotification(uri: uri, diagnostics: analysis.diagnostics)]
            case "textDocument/didChange":
                guard let td = params["textDocument"] as? [String: Any],
                    let uri = td["uri"] as? String,
                    let changes = params["contentChanges"] as? [[String: Any]],
                    let text = changes.last?["text"] as? String
                else { return [] }
                let analysis = updateDocument(uri: uri, text: text)
                return [Self.diagnosticsNotification(uri: uri, diagnostics: analysis.diagnostics)]
            case "textDocument/didClose":
                if let td = params["textDocument"] as? [String: Any], let uri = td["uri"] as? String {
                    closeDocument(uri: uri)
                    return [Self.diagnosticsNotification(uri: uri, diagnostics: [])]
                }
                return []
            case "textDocument/documentSymbol":
                let uri = (params["textDocument"] as? [String: Any])?["uri"] as? String ?? ""
                let syms = documentSymbols(uri: uri).map(Self.encodeSymbol)
                return [Self.jsonResponse(id: id, result: syms)]
            case "textDocument/hover":
                let uri = (params["textDocument"] as? [String: Any])?["uri"] as? String ?? ""
                let posObj = params["position"] as? [String: Any]
                let pos = LSPPosition(
                    line: posObj?["line"] as? Int ?? 0,
                    character: posObj?["character"] as? Int ?? 0
                )
                if let h = hover(uri: uri, position: pos) {
                    return [Self.jsonResponse(id: id, result: ["contents": ["kind": "markdown", "value": h.markdown]])]
                }
                return [Self.jsonResponse(id: id, result: NSNull())]
            default:
                if id != nil {
                    return [Self.jsonResponse(id: id, result: NSNull())]
                }
                return []
        }
    }

    private static func jsonResponse(id: Any?, result: Any) -> Data {
        var dict: [String: Any] = ["jsonrpc": "2.0", "result": result]
        dict["id"] = id ?? NSNull()
        return (try? JSONSerialization.data(withJSONObject: dict)) ?? Data()
    }

    private static func diagnosticsNotification(uri: String, diagnostics: [LSPDiagnostic]) -> Data {
        let diagDicts: [[String: Any]] = diagnostics.map { d in
            [
                "range": encodeRange(d.range),
                "severity": d.severity,
                "source": d.source,
                "message": d.message
            ]
        }
        let dict: [String: Any] = [
            "jsonrpc": "2.0",
            "method": "textDocument/publishDiagnostics",
            "params": ["uri": uri, "diagnostics": diagDicts]
        ]
        return (try? JSONSerialization.data(withJSONObject: dict)) ?? Data()
    }

    private static func encodeRange(_ r: LSPRange) -> [String: Any] {
        [
            "start": ["line": r.start.line, "character": r.start.character],
            "end": ["line": r.end.line, "character": r.end.character]
        ]
    }

    private static func encodeSymbol(_ s: LSPDocumentSymbol) -> [String: Any] {
        var dict: [String: Any] = [
            "name": s.name,
            "kind": s.kind,
            "range": encodeRange(s.range),
            "selectionRange": encodeRange(s.selectionRange)
        ]
        if let detail = s.detail { dict["detail"] = detail }
        return dict
    }
}
