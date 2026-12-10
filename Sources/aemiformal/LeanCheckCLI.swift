internal import FormalSupport
internal import Foundation
internal import LeanKernel

#if canImport(Darwin)
    internal import Darwin
#else
    internal import Glibc
#endif

extension AemiFormalCLI {
    private struct LeanCheckOptions {
        var filePath: String
        var allowed = LeanChecker.standardAxioms
        var maxBytes = 1024 * 1024 * 1024  // 1 GiB
        var maxNodes = 25_000_000
        var maxSteps = 500_000_000
        var workers = 1
        var jsonOutput = false
    }

    static func runLeanCheck(args: [String]) async {
        let options = parseLeanCheckOptions(args)
        guard let data = try? Data(contentsOf: URL(fileURLWithPath: options.filePath)) else {
            fail("cannot read export file \(options.filePath)", code: 66)
        }
        do {
            var budget = Budget(
                maxSteps: options.maxSteps,
                maxDepth: 4096,
                maxBytes: options.maxBytes,
                maxNodes: options.maxNodes
            )
            let env = try LeanExportParser.parse(bytes: [UInt8](data), budget: &budget)
            let report: LeanChecker.Report
            if options.workers > 1 {
                report = try await LeanChecker.checkAllParallel(
                    env: env,
                    budget: budget,
                    allowedAxioms: options.allowed,
                    workers: options.workers
                )
            } else {
                var checker = LeanChecker(env: env, budget: budget)
                report = try checker.checkAll(allowedAxioms: options.allowed)
            }
            if options.jsonOutput {
                print(
                    "{\"status\":\"ok\",\"checkedDeclarations\":\(report.checkedDeclarations),\"exprNodes\":\(env.exprs.count)}"
                )
            } else {
                print(
                    "aemiformal lean-check: ok (\(report.checkedDeclarations) declaration(s), \(env.exprs.count) expr nodes verified)"
                )
            }
            exit(0)
        } catch {
            if options.jsonOutput {
                let escaped = "\(error)".replacing("\"", with: "\\\"")
                print("{\"status\":\"failed\",\"error\":\"\(escaped)\"}")
            } else {
                fputs("aemiformal lean-check: failed: \(error)\n", stderr)
            }
            exit(1)
        }
    }

    private static func parseLeanCheckOptions(_ args: [String]) -> LeanCheckOptions {
        var opts = LeanCheckOptions(filePath: "")
        var positional: [String] = []
        var idx = 0
        while idx < args.count {
            switch args[idx] {
                case "--allow-axiom":
                    guard idx + 1 < args.count else { fail("missing value for --allow-axiom", code: 64) }
                    opts.allowed.insert(args[idx + 1])
                    idx += 2
                case "--workers":
                    guard idx + 1 < args.count, let n = Int(args[idx + 1]), n >= 1 else {
                        fail("invalid --workers", code: 64)
                    }
                    opts.workers = n
                    idx += 2
                case "--max-bytes":
                    guard idx + 1 < args.count, let n = Int(args[idx + 1]), n >= 1 else {
                        fail("invalid --max-bytes", code: 64)
                    }
                    opts.maxBytes = n
                    idx += 2
                case "--max-nodes":
                    guard idx + 1 < args.count, let n = Int(args[idx + 1]), n >= 1 else {
                        fail("invalid --max-nodes", code: 64)
                    }
                    opts.maxNodes = n
                    idx += 2
                case "--max-steps":
                    guard idx + 1 < args.count, let n = Int(args[idx + 1]), n >= 1 else {
                        fail("invalid --max-steps", code: 64)
                    }
                    opts.maxSteps = n
                    idx += 2
                case "--json":
                    opts.jsonOutput = true
                    idx += 1
                default:
                    positional.append(args[idx])
                    idx += 1
            }
        }
        guard positional.count == 1 else {
            fail(
                "usage: aemiformal lean-check <export> [--workers N] [--allow-axiom NAME] [--max-bytes N] [--max-nodes N] [--max-steps N] [--json]",
                code: 64
            )
        }
        opts.filePath = positional[0]
        return opts
    }
}
