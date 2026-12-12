internal import FormalSupport
internal import Foundation
internal import LeanKernel

extension AFormalCLI {
    static func runOLeanInspect(args: [String]) {
        var positional: [String] = []
        var jsonOutput = false
        var loadEnv = false
        for arg in args {
            if arg == "--json" {
                jsonOutput = true
            } else if arg == "--load" {
                loadEnv = true
            } else {
                positional.append(arg)
            }
        }
        guard positional.count == 1 else {
            fail("usage: aformal olean-inspect <file.olean> [--load] [--json]", code: 64)
        }
        guard let data = try? Data(contentsOf: URL(fileURLWithPath: positional[0])) else {
            fail("cannot read olean file \(positional[0])", code: 66)
        }
        do {
            var budget = Budget(
                maxSteps: 500_000_000,
                maxDepth: 4096,
                maxBytes: 1024 * 1024 * 1024,
                maxNodes: 25_000_000
            )
            let reader = try LeanOLeanReader(bytes: [UInt8](data), budget: &budget)
            let summary = try reader.inspectModule(budget: &budget)
            var loadedDecls = 0
            var loadedExprs = 0
            if loadEnv {
                let env = try reader.loadEnvironment(budget: &budget)
                loadedDecls = env.declarationOrder.count
                loadedExprs = env.exprs.count
            }
            if jsonOutput {
                let extra = loadEnv ? ",\"loadedDeclarations\":\(loadedDecls),\"exprNodes\":\(loadedExprs)" : ""
                print(
                    "{\"status\":\"ok\",\"leanVersion\":\"\(summary.header.leanVersion)\",\"gitHash\":\"\(summary.header.gitHash)\",\"usesGMP\":\(summary.header.usesGMP),\"imports\":\(summary.imports.count),\"constNames\":\(summary.constNames.count),\"constants\":\(summary.constantCount),\"extraConstNames\":\(summary.extraConstCount)\(extra)}"
                )
            } else {
                let extra = loadEnv ? ", decoded \(loadedDecls) decl(s) / \(loadedExprs) expr node(s)" : ""
                print(
                    "aformal olean-inspect: Lean \(summary.header.leanVersion) (\(summary.header.gitHash.prefix(12))), \(summary.imports.count) import(s), \(summary.constNames.count) constant(s)\(extra)"
                )
            }
            exit(0)
        } catch {
            if jsonOutput {
                let escaped = "\(error)".replacing("\"", with: "\\\"")
                print("{\"status\":\"failed\",\"error\":\"\(escaped)\"}")
            } else {
                writeStderr("aformal olean-inspect: failed: \(error)\n")
            }
            exit(1)
        }
    }
}
