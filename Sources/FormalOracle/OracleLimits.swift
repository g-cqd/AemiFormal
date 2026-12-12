/// Resource limits bounding a single oracle subprocess or in-process run (Roadmap 0043).
public struct OracleLimits: Equatable, Sendable {
    public let timeoutSeconds: Int
    public let maxOutputBytes: Int
    public let maxStates: Int

    public init(timeoutSeconds: Int = 60, maxOutputBytes: Int = 16 * 1024 * 1024, maxStates: Int = 1_000_000) {
        self.timeoutSeconds = Self.clampedTimeoutSeconds(timeoutSeconds)
        self.maxOutputBytes = max(1024, maxOutputBytes)
        self.maxStates = max(1, maxStates)
    }

    /// @fc:proof realizes smt2:clampedTimeoutSeconds
    /// @fc:spec ensures: result >= 1
    /// @fc:spec ensures: result <= 3600
    public static func clampedTimeoutSeconds(_ seconds: Int) -> Int {
        if seconds < 1 { return 1 }
        if seconds > 3600 { return 3600 }
        return seconds
    }
}
