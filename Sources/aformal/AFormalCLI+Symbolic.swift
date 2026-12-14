internal import FormalSupport
internal import Foundation
internal import Symbolic
internal import TLACore

#if canImport(Darwin)
    internal import Darwin
#else
    internal import Glibc
#endif

extension AFormalCLI {
    private struct SymbolicCLIOptions {
        var file: String?
        var mode = "ic3"
        var initName = "Init"
        var nextName = "Next"
        var invName = "Inv"
        var typeInvName: String?
        var depth = 16
        var bitWidth = 16
        var jsonOutput = false
    }

    static func runSymbolic(args: [String]) {
        var opts = SymbolicCLIOptions()
        var idx = 0
        while idx < args.count {
            switch args[idx] {
                case "--mode":
                    guard idx + 1 < args.count else { fail("missing value for --mode", code: 64) }
                    opts.mode = args[idx + 1]
                    idx += 2
                case "--init":
                    guard idx + 1 < args.count else { fail("missing value for --init", code: 64) }
                    opts.initName = args[idx + 1]
                    idx += 2
                case "--next":
                    guard idx + 1 < args.count else { fail("missing value for --next", code: 64) }
                    opts.nextName = args[idx + 1]
                    idx += 2
                case "--inv":
                    guard idx + 1 < args.count else { fail("missing value for --inv", code: 64) }
                    opts.invName = args[idx + 1]
                    idx += 2
                case "--type-inv":
                    guard idx + 1 < args.count else { fail("missing value for --type-inv", code: 64) }
                    opts.typeInvName = args[idx + 1]
                    idx += 2
                case "--depth":
                    guard idx + 1 < args.count, let d = Int(args[idx + 1]), d >= 0 else {
                        fail("invalid --depth", code: 64)
                    }
                    opts.depth = d
                    idx += 2
                case "--width":
                    guard idx + 1 < args.count, let w = Int(args[idx + 1]), w >= 2, w <= 64 else {
                        fail("invalid --width", code: 64)
                    }
                    opts.bitWidth = w
                    idx += 2
                case "--json":
                    opts.jsonOutput = true
                    idx += 1
                default:
                    if opts.file == nil { opts.file = args[idx] }
                    idx += 1
            }
        }
        guard let path = opts.file, let text = try? String(contentsOfFile: path, encoding: .utf8) else {
            fail("usage: aformal symbolic <spec.tla> [--mode bmc|inductive|kinduction|ic3]", code: 64)
        }

        do {
            var budget = Budget(maxSteps: 10_000_000, maxStates: 500_000)
            let module = try TLAParser.parse(text, budget: &budget)
            let config = SymbolicConfig(
                initName: opts.initName,
                nextName: opts.nextName,
                invariantName: opts.invName,
                typeInvariantName: opts.typeInvName,
                bitWidth: opts.bitWidth,
                maxDepth: opts.depth
            )
            let result: SymbolicResult
            switch opts.mode {
                case "bmc":
                    result = try SymbolicChecker.checkBMC(module: module, config: config, budget: &budget)
                case "inductive":
                    result = try SymbolicChecker.checkInductive(module: module, config: config, budget: &budget)
                case "kinduction":
                    result = try SymbolicChecker.checkKInduction(module: module, config: config, budget: &budget)
                case "ic3":
                    result = try SymbolicChecker.checkIC3(module: module, config: config, budget: &budget)
                default:
                    fail("unknown symbolic mode `\(opts.mode)`", code: 64)
            }
            emitSymbolicResult(result, json: opts.jsonOutput)
            switch result {
                case .proved: exit(0)
                case .boundedSafe: exit(2)
                case .counterexample, .inconclusive: exit(1)
            }
        } catch {
            fail("\(error)", code: 1)
        }
    }

    private static func emitSymbolicResult(_ result: SymbolicResult, json: Bool) {
        switch result {
            case .proved(let method, let depth, let lemmas):
                if json {
                    print(
                        "{\"verdict\":\"proved\",\"method\":\"\(method.rawValue)\",\"depth\":\(depth),\"lemmas\":\(lemmas)}"
                    )
                } else {
                    print("PROVED (\(method.rawValue), depth=\(depth), lemmas=\(lemmas))")
                }
            case .boundedSafe(let depth):
                if json {
                    print("{\"verdict\":\"bounded_safe\",\"depth\":\(depth)}")
                } else {
                    print("BOUNDED SAFE up to depth \(depth)")
                }
            case .counterexample(let trace, let depth):
                if json {
                    print("{\"verdict\":\"counterexample\",\"depth\":\(depth),\"states\":\(trace.count)}")
                } else {
                    print("COUNTEREXAMPLE at depth \(depth) (\(trace.count) states):")
                    for (idx, state) in trace.enumerated() {
                        let body = state.sorted(by: { $0.key < $1.key }).map { "\($0.key)=\($0.value)" }
                            .joined(separator: ", ")
                        print("  State \(idx): \(body)")
                    }
                }
            case .inconclusive(let depth, let reason):
                if json {
                    print("{\"verdict\":\"inconclusive\",\"depth\":\(depth)}")
                } else {
                    print("INCONCLUSIVE (depth=\(depth)): \(reason)")
                }
        }
    }
}
