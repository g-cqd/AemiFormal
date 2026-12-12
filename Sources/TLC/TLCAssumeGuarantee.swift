public import FormalSupport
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

/// Report of a compositional Assume-Guarantee verification run (Roadmap 0031).
public struct AssumeGuaranteeReport: Equatable, Sendable {
    public let componentResults: [(name: String, result: TLCResult)]
    public let allPassed: Bool

    public static func == (lhs: AssumeGuaranteeReport, rhs: AssumeGuaranteeReport) -> Bool {
        lhs.allPassed == rhs.allPassed
            && lhs.componentResults.count == rhs.componentResults.count
            && zip(lhs.componentResults, rhs.componentResults)
                .allSatisfy {
                    $0.name == $1.name && $0.result == $1.result
                }
    }
}

extension TLCChecker {
    /// Compositional Assume-Guarantee verification: checks each component independently under its
    /// environment assumptions and verifies its local guarantee invariants (Roadmap 0031).
    public static func checkAssumeGuarantee(
        components: [AssumeGuaranteeComponent],
        budget: inout Budget
    ) throws(TLAError) -> AssumeGuaranteeReport {
        var results: [(name: String, result: TLCResult)] = []
        results.reserveCapacity(components.count)
        var allOK = !components.isEmpty
        for comp in components {
            let res = try TLCChecker.check(module: comp.module, config: comp.config, budget: &budget)
            if res.verdict != .ok { allOK = false }
            results.append((comp.name, res))
        }
        return AssumeGuaranteeReport(componentResults: results, allPassed: allOK)
    }
}
