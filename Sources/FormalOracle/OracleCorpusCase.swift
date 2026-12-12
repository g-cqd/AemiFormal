/// One conformance corpus test case (compatible with `tlaplus/Examples` manifests, Roadmap 0043).
public struct OracleCorpusCase: Equatable, Sendable {
    public let name: String
    public let specText: String
    public let cfgText: String
    public let configName: String
    public let expectedDistinctStates: Int?
    public let expectedVerdict: OracleVerdict

    public init(
        name: String,
        specText: String,
        cfgText: String,
        configName: String = "MC.cfg",
        expectedDistinctStates: Int? = nil,
        expectedVerdict: OracleVerdict? = nil
    ) {
        self.name = name
        self.specText = specText
        self.cfgText = cfgText
        self.configName = configName
        self.expectedDistinctStates = expectedDistinctStates
        if let explicit = expectedVerdict {
            self.expectedVerdict = explicit
        } else if OracleOutputParser.isBuggyControl(configPath: configName) {
            self.expectedVerdict = .invariantViolated(name: "")
        } else {
            self.expectedVerdict = .ok
        }
    }

    /// True whenever `configName` is a `.buggy.cfg` control (must fail verification).
    public var isBuggyControl: Bool {
        OracleOutputParser.isBuggyControl(configPath: configName)
    }
}
