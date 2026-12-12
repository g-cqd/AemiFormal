/// Result of an ample-set Partial-Order Reduction (POR) BFS check (Roadmap 0031).
public struct TLCPORResult: Equatable, Sendable {
    public let result: TLCResult
    public let ampleReductions: Int
}
