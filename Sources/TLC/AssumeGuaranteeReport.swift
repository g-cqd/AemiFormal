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
