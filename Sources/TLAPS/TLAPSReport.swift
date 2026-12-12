/// Aggregate report returned by ``TLAPSChecker``.
public struct TLAPSReport: Equatable, Sendable {
    public struct Entry: Equatable, Sendable {
        public let obligation: TLAPSObligation
        public let status: TLAPSObligationStatus
    }

    public let entries: [Entry]

    public var allProved: Bool {
        !entries.isEmpty && entries.allSatisfy { $0.status == .proved }
    }

    public var provedCount: Int { entries.filter { $0.status == .proved }.count }
    public var omittedCount: Int { entries.filter { $0.status == .omitted }.count }
    public var failedCount: Int {
        entries.filter {
            if case .failed = $0.status { return true }
            return false
        }
        .count
    }

    /// @fc:proof realizes smt2:unprovedCount
    /// @fc:spec requires: total >= 0
    /// @fc:spec requires: proved >= 0
    /// @fc:spec requires: proved <= total
    /// @fc:spec ensures: result >= 0
    /// @fc:spec ensures: result <= total
    /// @fc:spec ensures: proved + result == total
    public static func unprovedCount(total: Int, proved: Int) -> Int {
        total - proved
    }
}
