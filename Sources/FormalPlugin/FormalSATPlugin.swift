internal import FormalSAT
public import FormalSupport

/// Built-in ``FormalSAT`` SMT-LIB 2 solver plugin.
public struct FormalSATPlugin: FormalPlugin {
    public let id = "aemiformal.smt"
    public let name = "FormalSAT SMT-LIB 2 Solver"
    public let kind: FormalPluginKind = .solver
    public let supportedArtifacts: Set<FormalArtifactKind> = [.smt2Script]

    public init() {}

    public func execute(
        _ request: FormalPluginRequest,
        budget: inout Budget
    ) throws(FormalPluginError) -> FormalPluginResponse {
        do {
            let script = try SMTLibParser.parse(request.source, budget: &budget)
            let results = try SMTSolver.runWithOutput(script: script, budget: &budget).results
            let allUnsat = !results.isEmpty && results.allSatisfy { $0 == .unsat }
            let summary = results.map(\.rawValue).joined(separator: ",")
            return FormalPluginResponse(
                status: allUnsat ? .ok : .violated,
                summary: summary,
                metrics: ["checks": results.count]
            )
        } catch {
            throw .executionFailed("\(error)")
        }
    }
}
