/// Result of loading a ``FormalContainer`` with per-section integrity verification (Roadmap 0041).
///
/// Intact sections are returned even if other sections were damaged, while every corrupted section
/// is explicitly named in `damagedSections`.
public struct FormalContainerRecovery: Equatable, Sendable {
    public let version: UInt32
    public let intactSections: [FormalContainerSection]
    public let damagedSections: [String]
    public let headerSealValid: Bool

    public var isFullyIntact: Bool {
        headerSealValid && damagedSections.isEmpty
    }

    public init(
        version: UInt32,
        intactSections: [FormalContainerSection],
        damagedSections: [String],
        headerSealValid: Bool
    ) {
        self.version = version
        self.intactSections = intactSections
        self.damagedSections = damagedSections
        self.headerSealValid = headerSealValid
    }
}
