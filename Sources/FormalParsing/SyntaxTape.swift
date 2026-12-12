public import FormalSupport

/// Flat-array AST tape with byte ranges and non-fatal diagnostics (Roadmap 0039 + 0005).
public struct SyntaxTape: Equatable, Sendable {
    public private(set) var slots: [TapeSlot] = []
    public private(set) var diagnostics: [Diagnostic] = []

    public init() {}

    @discardableResult
    public mutating func append(_ slot: TapeSlot) -> Int32 {
        let id = Int32(slots.count)
        slots.append(slot)
        return id
    }

    public mutating func recordDiagnostic(_ diag: Diagnostic) {
        diagnostics.append(diag)
    }
}
