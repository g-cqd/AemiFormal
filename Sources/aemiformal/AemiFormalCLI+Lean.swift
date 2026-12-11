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
        var oleanPaths: [String] = []
        var targetOnly = false
        var allowed = LeanChecker.standardAxioms
        var maxBytes = 1024 * 1024 * 1024  // 1 GiB
        var maxNodes = 25_000_000
        var maxSteps = 500_000_000
        var workers = 1
        var jsonOutput = false
    }

    static func runLeanCheck(args: [String]) async {
        let options = parseLeanCheckOptions(args)
        guard let handle = try? FileHandle(forReadingFrom: URL(fileURLWithPath: options.filePath)) else {
            fail("cannot read export file \(options.filePath)", code: 66)
        }
        defer { try? handle.close() }
        do {
            var budget = Budget(
                maxSteps: options.maxSteps,
                maxDepth: 4096,
                maxBytes: options.maxBytes,
                maxNodes: options.maxNodes
            )
            let peekData = (try? handle.read(upToCount: 64)) ?? Data()
            try? handle.seek(toOffset: 0)
            let peekBytes = [UInt8](peekData)
            var env: LeanEnvironment
            var checkRange: Range<Int>?
            if !options.oleanPaths.isEmpty {
                guard let data = try? Data(contentsOf: URL(fileURLWithPath: options.filePath)) else {
                    fail("cannot read export file \(options.filePath)", code: 66)
                }
                let rootName = URL(fileURLWithPath: options.filePath).deletingPathExtension().lastPathComponent
                let loaded = try LeanOLeanLoader.loadWithImports(
                    rootName: rootName,
                    rootBytes: [UInt8](data),
                    resolveImport: { modName throws(LeanError) in
                        try resolveOLeanFile(moduleName: modName, searchPaths: options.oleanPaths)
                    },
                    budget: &budget
                )
                env = loaded.environment
                if options.targetOnly { checkRange = loaded.targetDeclarationRange }
            } else if peekBytes.first == 0x7B
                || (peekBytes.count >= 4 && peekBytes[0] == 0xEF && peekBytes[1] == 0xBB && peekBytes[2] == 0xBF
                    && peekBytes[3] == 0x7B)
            {
                env = try LeanExportParser.parseNDJSONStream(
                    readChunk: { () throws(LeanError) -> [UInt8] in
                        guard let chunk = try? handle.read(upToCount: 256 * 1024), !chunk.isEmpty else { return [] }
                        return [UInt8](chunk)
                    },
                    budget: &budget
                )
            } else {
                guard let data = try? Data(contentsOf: URL(fileURLWithPath: options.filePath)) else {
                    fail("cannot read export file \(options.filePath)", code: 66)
                }
                env = try LeanExportParser.parse(bytes: [UInt8](data), budget: &budget)
            }
            env.sealForChecking()
            let range = checkRange ?? (0 ..< env.declarationOrder.count)
            let report = try await LeanChecker.checkRangeParallel(
                env: env,
                range: range,
                budget: budget,
                allowedAxioms: options.allowed,
                workers: options.workers,
                collectAxiomReport: false
            )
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
                writeStderr("aemiformal lean-check: failed: \(error)\n")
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
                case "--olean-path":
                    guard idx + 1 < args.count else { fail("missing value for --olean-path", code: 64) }
                    opts.oleanPaths.append(args[idx + 1])
                    idx += 2
                case "--target-only":
                    opts.targetOnly = true
                    idx += 1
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

    private static func resolveOLeanFile(moduleName: String, searchPaths: [String]) throws(LeanError) -> [UInt8] {
        let rel = LeanOLeanLoader.relativePath(for: moduleName)
        for root in searchPaths {
            let candidate = root.hasSuffix("/") ? root + rel : root + "/" + rel
            if let data = try? Data(contentsOf: URL(fileURLWithPath: candidate)) {
                return [UInt8](data)
            }
        }
        throw .parseError(line: 0, message: "cannot locate .olean for import `\(moduleName)` in \(searchPaths)")
    }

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
            fail("usage: aemiformal olean-inspect <file.olean> [--load] [--json]", code: 64)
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
                    "aemiformal olean-inspect: Lean \(summary.header.leanVersion) (\(summary.header.gitHash.prefix(12))), \(summary.imports.count) import(s), \(summary.constNames.count) constant(s)\(extra)"
                )
            }
            exit(0)
        } catch {
            if jsonOutput {
                let escaped = "\(error)".replacing("\"", with: "\\\"")
                print("{\"status\":\"failed\",\"error\":\"\(escaped)\"}")
            } else {
                writeStderr("aemiformal olean-inspect: failed: \(error)\n")
            }
            exit(1)
        }
    }
}
