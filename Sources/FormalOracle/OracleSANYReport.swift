/// Summary extracted from SANY's `tla2sany.xml.XMLExporter -o` XML output (Roadmap 0043).
public struct OracleSANYReport: Equatable, Sendable {
    public let moduleName: String?
    public let operatorCount: Int
    public let locatedNodeCount: Int
    public let maxLevel: Int

    public init(moduleName: String?, operatorCount: Int, locatedNodeCount: Int, maxLevel: Int) {
        self.moduleName = moduleName
        self.operatorCount = operatorCount
        self.locatedNodeCount = locatedNodeCount
        self.maxLevel = maxLevel
    }
}
