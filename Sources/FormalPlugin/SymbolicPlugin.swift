public import FormalSupport
internal import Symbolic
internal import TLACore

/// Built-in ``SymbolicChecker`` (BMC / k-induction / IC3) plugin.
public struct SymbolicPlugin: FormalPlugin {
    public let id = "aemiformal.symbolic"
    public let name = "Symbolic BMC / k-Induction / IC3 Checker"
    public let kind: FormalPluginKind = .checker
    public let supportedArtifacts: Set<FormalArtifactKind> = [.tlaModule]

    public init() {}

    public func execute(
        _ request: FormalPluginRequest,
        budget: inout Budget
    ) throws(FormalPluginError) -> FormalPluginResponse {
        do {
            let module = try TLAParser.parse(request.source, budget: &budget)
            let mode = request.options["mode"] ?? "ic3"
            let inv = request.options["invariant"] ?? "Inv"
            let bits = Int(request.options["bits"] ?? "16") ?? 16
            let cfg = SymbolicConfig(invariantName: inv, bitWidth: bits)
            let res: SymbolicResult
            switch mode {
                case "bmc": res = try SymbolicChecker.checkBMC(module: module, config: cfg, budget: &budget)
                case "inductive": res = try SymbolicChecker.checkInductive(module: module, config: cfg, budget: &budget)
                case "kinduction":
                    res = try SymbolicChecker.checkKInduction(module: module, config: cfg, budget: &budget)
                default: res = try SymbolicChecker.checkIC3(module: module, config: cfg, budget: &budget)
            }
            switch res {
                case .proved(_, let k, let lemmas):
                    return FormalPluginResponse(
                        status: .ok,
                        summary: "proved",
                        metrics: ["depth": k, "lemmas": lemmas]
                    )
                case .boundedSafe(let k):
                    return FormalPluginResponse(status: .incomplete, summary: "bounded-safe", metrics: ["depth": k])
                case .counterexample(let trace, _):
                    return FormalPluginResponse(
                        status: .violated,
                        summary: "counterexample",
                        metrics: ["traceLength": trace.count]
                    )
                case .inconclusive(_, let reason):
                    return FormalPluginResponse(status: .incomplete, summary: reason)
            }
        } catch {
            throw .executionFailed("\(error)")
        }
    }
}
