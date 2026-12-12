/// Complete captured outcome of one oracle execution (Roadmap 0043).
public struct OracleRunResult: Equatable, Sendable {
    public let tool: OracleToolKind
    public let verdict: OracleVerdict
    public let distinctStates: Int?
    public let transitionsChecked: Int?
    public let diameter: Int?
    public let exitCode: Int32
    public let durationMs: Double
    public let stdout: String
    public let stderr: String

    public init(
        tool: OracleToolKind,
        verdict: OracleVerdict,
        distinctStates: Int? = nil,
        transitionsChecked: Int? = nil,
        diameter: Int? = nil,
        exitCode: Int32 = 0,
        durationMs: Double = 0,
        stdout: String = "",
        stderr: String = ""
    ) {
        self.tool = tool
        self.verdict = verdict
        self.distinctStates = distinctStates
        self.transitionsChecked = transitionsChecked
        self.diameter = diameter
        self.exitCode = exitCode
        self.durationMs = durationMs
        self.stdout = stdout
        self.stderr = stderr
    }
}
