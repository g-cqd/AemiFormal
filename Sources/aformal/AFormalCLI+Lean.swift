internal import FormalSupport
internal import Foundation
internal import LeanKernel

#if canImport(Darwin)
    internal import Darwin
#else
    internal import Glibc
#endif

extension AFormalCLI {
    private struct LeanCheckOptions {
        var filePath: String
        var oleanPaths: [String] = []
        var targetOnly = false
        var allowed = LeanChecker.standardAxioms
        var maxBytes = 1024 * 1024 * 1024  // 1 GiB
        var maxNodes = 25_000_000
        var maxSteps = 500_000_000
        var workers = 1
        var streamMode = false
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
                maxDepth: 65_536,
                maxBytes: options.maxBytes,
                maxNodes: options.maxNodes
            )
            let peekData = (try? handle.read(upToCount: 64)) ?? Data()
            try? handle.seek(toOffset: 0)
            let peekBytes = [UInt8](peekData)
            if options.streamMode {
                try runStreamLeanCheck(fd: handle.fileDescriptor, options: options, budget: &budget)
                exit(0)
            }
            var (env, checkRange) = try loadLeanEnvironment(
                handle: handle,
                peekBytes: peekBytes,
                options: options,
                budget: &budget
            )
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
                    "aformal lean-check: ok (\(report.checkedDeclarations) declaration(s), \(env.exprs.count) expr nodes verified)"
                )
            }
            exit(0)
        } catch {
            if options.jsonOutput {
                let escaped = "\(error)".replacing("\"", with: "\\\"")
                print("{\"status\":\"failed\",\"error\":\"\(escaped)\"}")
            } else {
                writeStderr("aformal lean-check: failed: \(error)\n")
            }
            exit(1)
        }
    }

    private static func loadLeanEnvironment(
        handle: FileHandle,
        peekBytes: [UInt8],
        options: LeanCheckOptions,
        budget: inout Budget
    ) throws(LeanError) -> (LeanEnvironment, Range<Int>?) {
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
            return (loaded.environment, options.targetOnly ? loaded.targetDeclarationRange : nil)
        }
        if peekBytes.first == 0x7B
            || (peekBytes.count >= 4 && peekBytes[0] == 0xEF && peekBytes[1] == 0xBB && peekBytes[2] == 0xBF
                && peekBytes[3] == 0x7B)
        {
            let fd = handle.fileDescriptor
            let env = try LeanExportParser.parseNDJSONStream(
                readChunk: { () throws(LeanError) -> [UInt8] in readChunkFromFD(fd) },
                budget: &budget
            )
            return (env, nil)
        }
        if peekBytes.count >= 5, peekBytes[0] == 0x6F, peekBytes[1] == 0x6C, peekBytes[2] == 0x65,
            peekBytes[3] == 0x61, peekBytes[4] == 0x6E
        {
            guard let data = try? Data(contentsOf: URL(fileURLWithPath: options.filePath)) else {
                fail("cannot read export file \(options.filePath)", code: 66)
            }
            return (try LeanExportParser.parse(bytes: [UInt8](data), budget: &budget), nil)
        }
        let fd = handle.fileDescriptor
        let env = try LeanExportParser.parseClassicStream(
            readChunk: { () throws(LeanError) -> [UInt8] in readChunkFromFD(fd) },
            budget: &budget
        )
        return (env, nil)
    }

    private static func runStreamLeanCheck(
        fd: Int32,
        options: LeanCheckOptions,
        budget: inout Budget
    ) throws(LeanError) {
        let sReport = try LeanChecker.checkClassicStream(
            readChunk: { () throws(LeanError) -> [UInt8] in readChunkFromFD(fd) },
            allowedAxioms: options.allowed,
            reclaimTheoremProofs: true,
            budget: &budget
        )
        if options.jsonOutput {
            print(
                "{\"status\":\"ok\",\"checkedDeclarations\":\(sReport.checkedDeclarations),\"peakExprNodes\":\(sReport.peakExprNodes),\"retainedExprNodes\":\(sReport.retainedExprNodes),\"reclaimedProofExprs\":\(sReport.reclaimedProofExprs)}"
            )
        } else {
            print(
                "aformal lean-check --stream: ok (\(sReport.checkedDeclarations) declaration(s), peak \(sReport.peakExprNodes) exprs, reclaimed \(sReport.reclaimedProofExprs) proof exprs)"
            )
        }
    }

    /// Zero-autorelease POSIX chunk reader so streaming 100M-line files stays in constant RAM on macOS & Linux.
    private static func readChunkFromFD(_ fd: Int32, chunkSize: Int = 512 * 1024) -> [UInt8] {
        var buf = [UInt8](repeating: 0, count: chunkSize)
        let n = buf.withUnsafeMutableBytes { raw in
            // SAFETY: `raw.baseAddress` is valid for `raw.count` bytes.
            unsafe read(fd, raw.baseAddress, raw.count)
        }
        if n <= 0 { return [] }
        if n < buf.count { buf.removeLast(buf.count - n) }
        return buf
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
                case "--stream":
                    opts.streamMode = true
                    idx += 1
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
                "usage: aformal lean-check <export> [--workers N] [--allow-axiom NAME] [--max-bytes N] [--max-nodes N] [--max-steps N] [--json]",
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
}
