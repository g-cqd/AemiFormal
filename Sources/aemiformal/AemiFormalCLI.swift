internal import FormalSupport
internal import Foundation
internal import LeanKernel
internal import TLACore
internal import TLC

#if canImport(Darwin)
    internal import Darwin
#else
    internal import Glibc
#endif

/// Lightweight CLI exposing AemiFormal's pure-Swift TLC model checker and independent Lean 4
/// kernel checker for direct use or invocation by `fcheck proofs`.
@main
struct AemiFormalCLI {
    static func main() async {
        let args = Array(CommandLine.arguments.dropFirst())
        guard let subcommand = args.first else {
            printUsage()
            exit(64)
        }
        let rest = Array(args.dropFirst())
        switch subcommand {
            case "tlc":
                await runTLC(args: rest)
            case "lean-check":
                await runLeanCheck(args: rest)
            case "olean-inspect":
                runOLeanInspect(args: rest)
            case "-h", "--help", "help":
                printUsage()
                exit(0)
            default:
                writeStderr("aemiformal: unknown subcommand `\(subcommand)`\n")
                printUsage()
                exit(64)
        }
    }

    private static func runTLC(args: [String]) async {
        var positional: [String] = []
        var workers = 1
        var maxStates = 250_000
        var noDeadlock = false
        var jsonOutput = false
        var idx = 0
        while idx < args.count {
            switch args[idx] {
                case "--workers":
                    guard idx + 1 < args.count, let n = Int(args[idx + 1]), n >= 1 else {
                        fail("invalid --workers", code: 64)
                    }
                    workers = n
                    idx += 2
                case "--max-states":
                    guard idx + 1 < args.count, let n = Int(args[idx + 1]), n >= 1 else {
                        fail("invalid --max-states", code: 64)
                    }
                    maxStates = n
                    idx += 2
                case "--no-deadlock", "-deadlock":
                    noDeadlock = true
                    idx += 1
                case "--json":
                    jsonOutput = true
                    idx += 1
                default:
                    positional.append(args[idx])
                    idx += 1
            }
        }
        guard positional.count == 2 else {
            fail(
                "usage: aemiformal tlc <spec.tla> <spec.cfg> [--workers N] [--max-states N] [--no-deadlock] [--json]",
                code: 64
            )
        }
        guard let specText = try? String(contentsOfFile: positional[0], encoding: .utf8),
            let cfgText = try? String(contentsOfFile: positional[1], encoding: .utf8)
        else { fail("cannot read TLA+ spec or config file", code: 66) }

        do {
            var budget = Budget(maxSteps: 20_000_000, maxStates: maxStates)
            let module = try TLAParser.parse(specText, budget: &budget)
            var config = try TLAConfig.parse(cfgText, budget: &budget)
            if noDeadlock { config.checkDeadlock = false }
            let result: TLCResult =
                if workers > 1 {
                    try await TLCChecker.checkParallel(
                        module: module,
                        config: config,
                        workers: workers,
                        budget: &budget
                    )
                } else {
                    try TLCChecker.check(module: module, config: config, budget: &budget)
                }
            var finalResult = result
            if result.verdict == .ok {
                for prop in config.properties {
                    let live = try TLCChecker.checkEventually(
                        module: module,
                        config: config,
                        property: prop,
                        budget: &budget
                    )
                    if live.verdict != .ok {
                        finalResult = live
                        break
                    }
                }
            }
            emitTLCResult(finalResult, json: jsonOutput)
            exit(finalResult.verdict == .ok ? 0 : 1)
        } catch {
            fail("\(error)", code: 1)
        }
    }

    private static func emitTLCResult(_ result: TLCResult, json: Bool) {
        let verdictStr: String
        let detail: String?
        switch result.verdict {
            case .ok:
                verdictStr = "ok"
                detail = nil
            case .invariantViolated(let name, let trace):
                verdictStr = "invariant-violated"
                detail = "\(name) (trace length \(trace.count))"
            case .deadlock(let trace):
                verdictStr = "deadlock"
                detail = "deadlock (trace length \(trace.count))"
            case .livenessViolated(let name, let stem, let cycle):
                verdictStr = "liveness-violated"
                detail = "\(name) (stem \(stem.count), cycle \(cycle.count))"
        }
        if json {
            let detailJSON = detail.map { ",\"detail\":\"\($0)\"" } ?? ""
            print(
                "{\"verdict\":\"\(verdictStr)\",\"distinctStates\":\(result.distinctStates),\"transitionsChecked\":\(result.transitionsChecked),\"diameter\":\(result.diameter)\(detailJSON)}"
            )
        } else {
            let suffix = detail.map { ": \($0)" } ?? ""
            print(
                "aemiformal tlc: \(verdictStr)\(suffix) (states=\(result.distinctStates), transitions=\(result.transitionsChecked), diameter=\(result.diameter))"
            )
        }
    }

    static func writeStderr(_ message: String) {
        FileHandle.standardError.write(Data(message.utf8))
    }

    private static func printUsage() {
        writeStderr(
            """
            usage:
              aemiformal tlc <spec.tla> <spec.cfg> [--workers N] [--max-states N] [--no-deadlock] [--json]
              aemiformal lean-check <export> [--workers N] [--allow-axiom NAME] [--json]
              aemiformal olean-inspect <file.olean> [--json]

            """
        )
    }

    static func fail(_ message: String, code: Int32) -> Never {
        writeStderr("aemiformal: \(message)\n")
        exit(code)
    }
}
