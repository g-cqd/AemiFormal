public import FormalSupport
internal import TLACore

extension TLAPSChecker {
    /// Parses and discharges every proof obligation in `source` in parallel across `workers` Swift tasks
    /// (deterministic output order matching declaration order).
    public static func checkParallel(
        source: String,
        bitWidth: Int = 16,
        constants: [String: Int] = [:],
        workers: Int = 4,
        budget: inout Budget
    ) async throws -> TLAPSReport {
        let doc = try TLAPSParser.parse(source, budget: &budget)
        let baseModule: TLAModule
        do {
            baseModule = try TLAParser.parse(doc.baseModuleSource, budget: &budget)
        } catch {
            throw TLAPSError.tlaParseFailed(error)
        }
        let obligations = try lowerObligations(theorems: doc.theorems)
        let workerCount = max(1, min(workers, obligations.count))
        if workerCount <= 1 {
            return try check(source: source, bitWidth: bitWidth, constants: constants, budget: &budget)
        }
        let ctx = DischargeContext(
            baseSource: doc.baseModuleSource,
            baseModule: baseModule,
            bitWidth: bitWidth,
            constants: constants
        )
        let chunk = (obligations.count + workerCount - 1) / workerCount
        var slices: [(Int, [TLAPSObligation])] = []
        var offset = 0
        while offset < obligations.count {
            let end = min(obligations.count, offset + chunk)
            slices.append((offset, Array(obligations[offset ..< end])))
            offset = end
        }
        let shardBudget = budget
        let entries = try await withThrowingTaskGroup(of: (Int, [TLAPSReport.Entry]).self) { group in
            for (startIdx, batch) in slices {
                group.addTask {
                    var localBudget = shardBudget
                    var out: [TLAPSReport.Entry] = []
                    out.reserveCapacity(batch.count)
                    for ob in batch {
                        let status = try discharge(obligation: ob, context: ctx, budget: &localBudget)
                        out.append(TLAPSReport.Entry(obligation: ob, status: status))
                    }
                    return (startIdx, out)
                }
            }
            var merged: [(Int, [TLAPSReport.Entry])] = []
            for try await pair in group { merged.append(pair) }
            merged.sort { $0.0 < $1.0 }
            var flat: [TLAPSReport.Entry] = []
            flat.reserveCapacity(obligations.count)
            for (_, list) in merged { flat.append(contentsOf: list) }
            return flat
        }
        return TLAPSReport(entries: entries)
    }
}
