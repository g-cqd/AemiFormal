internal import FormalSAT
public import FormalSupport
internal import PlusCal
internal import Symbolic
internal import TLACore
internal import TLAPS
internal import TLC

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

/// Built-in explicit-state ``TLCChecker`` plugin.
public struct TLCPlugin: FormalPlugin {
    public let id = "aemiformal.tlc"
    public let name = "TLC Explicit-State Model Checker"
    public let kind: FormalPluginKind = .checker
    public let supportedArtifacts: Set<FormalArtifactKind> = [.tlaModule]

    public init() {}

    public func execute(
        _ request: FormalPluginRequest,
        budget: inout Budget
    ) throws(FormalPluginError) -> FormalPluginResponse {
        do {
            let module = try TLAParser.parse(request.source, budget: &budget)
            let rawInvs = request.options["invariants"]?.split(separator: ",") ?? []
            var invs: [String] = []
            for sub in rawInvs {
                var s = sub
                while s.first == " " { s = s.dropFirst() }
                while s.last == " " { s = s.dropLast() }
                if !s.isEmpty { invs.append(String(s)) }
            }
            let config = TLAConfig(
                initName: request.options["init"] ?? "Init",
                nextName: request.options["next"] ?? "Next",
                invariants: invs
            )
            let res = try TLCChecker.check(module: module, config: config, budget: &budget)
            let isOK = (res.verdict == TLCResult.Verdict.ok)
            return FormalPluginResponse(
                status: isOK ? .ok : .violated,
                summary: isOK ? "ok" : "violated",
                metrics: ["distinctStates": res.distinctStates, "transitions": res.transitionsChecked]
            )
        } catch {
            throw .executionFailed("\(error)")
        }
    }
}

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

/// Built-in ``PlusCalTranslator`` plugin.
public struct PlusCalPlugin: FormalPlugin {
    public let id = "aemiformal.pluscal"
    public let name = "PlusCal-to-TLA+ Translator"
    public let kind: FormalPluginKind = .translator
    public let supportedArtifacts: Set<FormalArtifactKind> = [.plusCal]

    public init() {}

    public func execute(
        _ request: FormalPluginRequest,
        budget: inout Budget
    ) throws(FormalPluginError) -> FormalPluginResponse {
        do {
            let tla = try PlusCalTranslator.translateToTLA(request.source, budget: &budget)
            return FormalPluginResponse(status: .ok, summary: tla, metrics: ["outputBytes": tla.utf8.count])
        } catch {
            throw .executionFailed("\(error)")
        }
    }
}

/// Built-in ``TLAPSChecker`` structured proof obligation plugin.
public struct TLAPSPlugin: FormalPlugin {
    public let id = "aemiformal.tlaps"
    public let name = "TLAPS Proof Obligation Checker"
    public let kind: FormalPluginKind = .proofVerifier
    public let supportedArtifacts: Set<FormalArtifactKind> = [.tlapsProof]

    public init() {}

    public func execute(
        _ request: FormalPluginRequest,
        budget: inout Budget
    ) throws(FormalPluginError) -> FormalPluginResponse {
        do {
            let bits = Int(request.options["bits"] ?? "16") ?? 16
            let report = try TLAPSChecker.check(source: request.source, bitWidth: bits, budget: &budget)
            let status: FormalPluginResponse.Status =
                if report.failedCount > 0 {
                    .violated
                } else if report.omittedCount > 0 {
                    .incomplete
                } else {
                    .ok
                }
            return FormalPluginResponse(
                status: status,
                summary: "\(report.provedCount)/\(report.entries.count) proved",
                metrics: [
                    "proved": report.provedCount,
                    "omitted": report.omittedCount,
                    "failed": report.failedCount
                ]
            )
        } catch {
            throw .executionFailed("\(error)")
        }
    }
}
