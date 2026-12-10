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
                runLeanCheck(args: rest)
            case "-h", "--help", "help":
                printUsage()
                exit(0)
            default:
                fputs("aemiformal: unknown subcommand `\(subcommand)`\n", stderr)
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

    private static func runLeanCheck(args: [String]) {
        var positional: [String] = []
        var allowed = LeanChecker.standardAxioms
        var maxBytes = 1024 * 1024 * 1024  // 1 GiB
        var maxNodes = 25_000_000
        var maxSteps = 500_000_000
        var jsonOutput = false
        var idx = 0
        while idx < args.count {
            switch args[idx] {
                case "--allow-axiom":
                    guard idx + 1 < args.count else { fail("missing value for --allow-axiom", code: 64) }
                    allowed.insert(args[idx + 1])
                    idx += 2
                case "--max-bytes":
                    guard idx + 1 < args.count, let n = Int(args[idx + 1]), n >= 1 else {
                        fail("invalid --max-bytes", code: 64)
                    }
                    maxBytes = n
                    idx += 2
                case "--max-nodes":
                    guard idx + 1 < args.count, let n = Int(args[idx + 1]), n >= 1 else {
                        fail("invalid --max-nodes", code: 64)
                    }
                    maxNodes = n
                    idx += 2
                case "--max-steps":
                    guard idx + 1 < args.count, let n = Int(args[idx + 1]), n >= 1 else {
                        fail("invalid --max-steps", code: 64)
                    }
                    maxSteps = n
                    idx += 2
                case "--json":
                    jsonOutput = true
                    idx += 1
                default:
                    positional.append(args[idx])
                    idx += 1
            }
        }
        guard positional.count == 1 else {
            fail(
                "usage: aemiformal lean-check <export.txt> [--allow-axiom NAME] [--max-bytes N] [--max-nodes N] [--max-steps N] [--json]",
                code: 64
            )
        }
        guard let data = try? Data(contentsOf: URL(fileURLWithPath: positional[0])) else {
            fail("cannot read export file \(positional[0])", code: 66)
        }
        do {
            var budget = Budget(maxSteps: maxSteps, maxDepth: 4096, maxBytes: maxBytes, maxNodes: maxNodes)
            let env = try LeanExportParser.parse(bytes: [UInt8](data), budget: &budget)
            var checker = LeanChecker(env: env, budget: budget)
            let report = try checker.checkAll(allowedAxioms: allowed)
            if jsonOutput {
                print(
                    "{\"status\":\"ok\",\"checkedDeclarations\":\(report.checkedDeclarations),\"exprNodes\":\(checker.env.exprs.count)}"
                )
            } else {
                print(
                    "aemiformal lean-check: ok (\(report.checkedDeclarations) declaration(s), \(checker.env.exprs.count) expr nodes verified)"
                )
            }
            exit(0)
        } catch {
            if jsonOutput {
                let escaped = "\(error)".replacing("\"", with: "\\\"")
                print("{\"status\":\"failed\",\"error\":\"\(escaped)\"}")
            } else {
                fputs("aemiformal lean-check: failed: \(error)\n", stderr)
            }
            exit(1)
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

    private static func printUsage() {
        fputs(
            """
            usage:
              aemiformal tlc <spec.tla> <spec.cfg> [--workers N] [--max-states N] [--json]
              aemiformal lean-check <export.txt> [--allow-axiom NAME] [--json]
            """,
            stderr
        )
    }

    private static func fail(_ message: String, code: Int32) -> Never {
        fputs("aemiformal: \(message)\n", stderr)
        exit(code)
    }
}
