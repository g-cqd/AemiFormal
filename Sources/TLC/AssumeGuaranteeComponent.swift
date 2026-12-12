public import TLACore

/// Specification of one component in a compositional Assume-Guarantee check (Roadmap 0031).
public struct AssumeGuaranteeComponent: Equatable, Sendable {
    public let name: String
    public let module: TLAModule
    public let config: TLAConfig

    public init(name: String, module: TLAModule, config: TLAConfig) {
        self.name = name
        self.module = module
        self.config = config
    }
}
