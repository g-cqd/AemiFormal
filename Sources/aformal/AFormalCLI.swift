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
struct AFormalCLI {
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
            case "smt-check":
                runSMTCheck(args: rest)
            case "symbolic":
                runSymbolic(args: rest)
            case "pluscal":
                runPlusCal(args: rest)
            case "tlaps":
                runTLAPS(args: rest)
            case "lsp":
                runLSP()
            case "oracle":
                runOracle(args: rest)
            case "-h", "--help", "help":
                printUsage()
                exit(0)
            default:
                writeStderr("aformal: unknown subcommand `\(subcommand)`\n")
                printUsage()
                exit(64)
        }
    }

    private struct TLCOptions {
        var positional: [String] = []
        var workers = 1
        var maxStates = 250_000
        var noDeadlock = false
        var frontierOnly = false
        var diskSpillDir: String?
        var maxSteps: Int?
        var jsonOutput = false
        var simulate = false
        var traces = 200
        var depth = 100
        var seed: UInt64 = 0x5EED_A3F1
    }

    private static func parseTLCOptions(_ args: [String]) -> TLCOptions {
        var opts = TLCOptions()
        var idx = 0
        while idx < args.count {
            switch args[idx] {
                case "--workers":
                    opts.workers = parsePositiveInt(args, at: idx + 1, flag: "--workers")
                    idx += 2
                case "--max-states":
                    opts.maxStates = parsePositiveInt(args, at: idx + 1, flag: "--max-states")
                    idx += 2
                case "--traces":
                    opts.traces = parsePositiveInt(args, at: idx + 1, flag: "--traces")
                    idx += 2
                case "--depth":
                    opts.depth = parsePositiveInt(args, at: idx + 1, flag: "--depth")
                    idx += 2
                case "--seed":
                    guard idx + 1 < args.count, let s = UInt64(args[idx + 1]) else {
                        fail("invalid --seed", code: 64)
                    }
                    opts.seed = s
                    idx += 2
                case "--simulate":
                    opts.simulate = true
                    idx += 1
                case "--no-deadlock", "-deadlock":
                    opts.noDeadlock = true
                    idx += 1
                case "--frontier-only":
                    opts.frontierOnly = true
                    idx += 1
                case "--disk-spill":
                    guard idx + 1 < args.count else { fail("missing path after --disk-spill", code: 64) }
                    opts.diskSpillDir = args[idx + 1]
                    idx += 2
                case "--max-steps":
                    opts.maxSteps = parsePositiveInt(args, at: idx + 1, flag: "--max-steps")
                    idx += 2
                case "--json":
                    opts.jsonOutput = true
                    idx += 1
                default:
                    opts.positional.append(args[idx])
                    idx += 1
            }
        }
        return opts
    }

    static func parsePositiveInt(_ args: [String], at index: Int, flag: String) -> Int {
        guard index < args.count, let n = Int(args[index]), n >= 1 else {
            fail("invalid \(flag)", code: 64)
        }
        return n
    }

    private static func runTLC(args: [String]) async {
        let opts = parseTLCOptions(args)
        guard opts.positional.count == 2 else {
            fail(
                "usage: aformal tlc <spec.tla> <spec.cfg> [--workers N] [--max-states N] [--simulate [--traces N] [--depth N] [--seed N]] [--no-deadlock] [--json]",
                code: 64
            )
        }
        guard let specText = try? String(contentsOfFile: opts.positional[0], encoding: .utf8),
            let cfgText = try? String(contentsOfFile: opts.positional[1], encoding: .utf8)
        else { fail("cannot read TLA+ spec or config file", code: 66) }

        do {
            let steps = opts.maxSteps ?? max(50_000_000, opts.maxStates * 100)
            var budget = Budget(maxSteps: steps, maxStates: opts.maxStates)
            let module = try TLAParser.parse(specText, budget: &budget)
            var config = try TLAConfig.parse(cfgText, budget: &budget)
            if opts.noDeadlock { config.checkDeadlock = false }
            let result: TLCResult =
                if opts.simulate {
                    try TLCChecker.simulate(
                        module: module,
                        config: config,
                        traces: opts.traces,
                        maxDepth: opts.depth,
                        seed: opts.seed,
                        budget: &budget
                    )
                } else if let spillDir = opts.diskSpillDir {
                    try TLCChecker.checkDiskSpilled(
                        module: module,
                        config: config,
                        spillDirectory: spillDir,
                        budget: &budget
                    )
                } else if opts.frontierOnly && opts.workers > 1 {
                    try await TLCChecker.checkFrontierOnlyParallel(
                        module: module,
                        config: config,
                        workers: opts.workers,
                        budget: &budget
                    )
                } else if opts.frontierOnly {
                    try TLCChecker.checkFrontierOnly(module: module, config: config, budget: &budget)
                } else if opts.workers > 1 {
                    try await TLCChecker.checkParallel(
                        module: module,
                        config: config,
                        workers: opts.workers,
                        budget: &budget
                    )
                } else {
                    try TLCChecker.check(module: module, config: config, budget: &budget)
                }
            var finalResult = result
            if !opts.simulate && result.verdict == .ok {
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
            emitTLCResult(finalResult, json: opts.jsonOutput)
            switch finalResult.verdict {
                case .ok: exit(0)
                case .boundedSafe: exit(2)
                case .invariantViolated, .deadlock, .livenessViolated: exit(1)
            }
        } catch {
            fail("\(error)", code: 1)
        }
    }

    private static func emitTLCResult(_ result: TLCResult, json: Bool) {
        print(json ? result.renderJSON() : result.renderTLA())
    }

    static func writeStderr(_ message: String) {
        FileHandle.standardError.write(Data(message.utf8))
    }

    private static func printUsage() {
        writeStderr(
            """
            usage:
              aformal tlc <spec.tla> <spec.cfg> [--workers N] [--max-states N] [--simulate] [--no-deadlock] [--json]
              aformal lean-check <export> [--workers N] [--allow-axiom NAME] [--json]
              aformal olean-inspect <file.olean> [--json]
              aformal smt-check <file.smt2> [--json]
              aformal symbolic <spec.tla> [--mode bmc|inductive|kinduction|ic3] [--inv NAME] [--depth N] [--width N] [--json]
              aformal pluscal <file.tla> [--check [--inv NAME]]

            """
        )
    }

    static func fail(_ message: String, code: Int32) -> Never {
        writeStderr("aformal: \(message)\n")
        exit(code)
    }
}
