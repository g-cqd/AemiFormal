public import FormalSupport
public import TLACore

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
