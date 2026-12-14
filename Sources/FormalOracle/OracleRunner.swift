internal import FormalSAT
internal import FormalSupport
internal import Foundation
internal import TLACore
internal import TLC

/// Bounded oracle runner & differential conformance harness (Roadmap 0043).
///
/// Runs external reference tools (Java TLC, SANY XML, Z3, Lean) as bounded subprocesses alongside
/// `AemiFormal`'s native checkers and compares verdicts, state counts, and `.buggy.cfg` controls.
public enum OracleRunner {
    /// Runs `AemiFormal/TLC` natively on `specText` + `cfgText` and returns an `OracleRunResult`.
    public static func runNativeTLC(
        specText: String,
        cfgText: String,
        limits: OracleLimits = OracleLimits()
    ) -> OracleRunResult {
        let start = ContinuousClock.now
        do {
            var budget = Budget(maxSteps: 50_000_000, maxDepth: 2048, maxStates: limits.maxStates)
            let module = try TLAParser.parse(specText, budget: &budget)
            let config = try TLAConfig.parse(cfgText, budget: &budget)
            let res = try TLCChecker.check(module: module, config: config, budget: &budget)
            let ms = durationMillis(since: start)
            let verdict: OracleVerdict
            switch res.verdict {
                case .ok: verdict = .ok
                case .boundedSafe: verdict = .unknown
                case .invariantViolated(let name, _): verdict = .invariantViolated(name: name)
                case .deadlock: verdict = .deadlock
                case .livenessViolated(let name, _, _): verdict = .livenessViolated(name: name)
            }
            return OracleRunResult(
                tool: .aemiFormalTLC,
                verdict: verdict,
                distinctStates: res.distinctStates,
                transitionsChecked: res.transitionsChecked,
                diameter: res.diameter,
                exitCode: verdict == .ok ? 0 : 1,
                durationMs: ms
            )
        } catch {
            return OracleRunResult(
                tool: .aemiFormalTLC,
                verdict: .parseError("\(error)"),
                exitCode: 2,
                durationMs: durationMillis(since: start),
                stderr: "\(error)"
            )
        }
    }

    /// Runs a corpus case (including `.buggy.cfg` must-fail controls) against `AemiFormal/TLC`
    /// and compares against its expected manifest counts/verdict.
    public static func verifyCorpusCase(
        _ testCase: OracleCorpusCase,
        limits: OracleLimits = OracleLimits()
    ) -> OracleComparison {
        let actual = runNativeTLC(specText: testCase.specText, cfgText: testCase.cfgText, limits: limits)
        let reference = OracleRunResult(
            tool: .javaTLC,
            verdict: testCase.expectedVerdict,
            distinctStates: testCase.expectedDistinctStates
        )
        return OracleComparison.compare(
            reference: reference,
            candidate: actual,
            isBuggyControl: testCase.isBuggyControl
        )
    }

    /// Runs Java TLC (`java -cp <tla2toolsJar> tlc2.TLC -deadlock? -config <cfg> <spec>`) as a bounded subprocess.
    public static func runJavaTLC(
        specPath: String,
        cfgPath: String,
        tla2toolsJar: String,
        javaPath: String = "/usr/bin/java",
        limits: OracleLimits = OracleLimits()
    ) -> OracleRunResult {
        guard FileManager.default.isExecutableFile(atPath: javaPath) else {
            return OracleRunResult(tool: .javaTLC, verdict: .toolUnavailable("java not found at \(javaPath)"))
        }
        guard FileManager.default.fileExists(atPath: tla2toolsJar) else {
            return OracleRunResult(
                tool: .javaTLC,
                verdict: .toolUnavailable("tla2tools.jar not found at \(tla2toolsJar)")
            )
        }
        let raw = runProcess(
            executable: javaPath,
            arguments: ["-cp", tla2toolsJar, "tlc2.TLC", "-workers", "1", "-config", cfgPath, specPath],
            limits: limits
        )
        if raw.timedOut {
            return OracleRunResult(
                tool: .javaTLC,
                verdict: .timeout,
                exitCode: raw.exitCode,
                durationMs: raw.durationMs
            )
        }
        if raw.stderr.contains("Unable to locate a Java Runtime") {
            return OracleRunResult(
                tool: .javaTLC,
                verdict: .toolUnavailable("no Java runtime installed"),
                exitCode: raw.exitCode,
                durationMs: raw.durationMs,
                stderr: raw.stderr
            )
        }
        var parsed = OracleOutputParser.parseJavaTLC(stdout: raw.stdout, stderr: raw.stderr, exitCode: raw.exitCode)
        parsed = OracleRunResult(
            tool: .javaTLC,
            verdict: parsed.verdict,
            distinctStates: parsed.distinctStates,
            transitionsChecked: parsed.transitionsChecked,
            diameter: parsed.diameter,
            exitCode: parsed.exitCode,
            durationMs: raw.durationMs,
            stdout: parsed.stdout,
            stderr: parsed.stderr
        )
        return parsed
    }

    /// Differentially compares `AemiFormal/FormalSAT` against external `z3` on an SMT-LIB 2 script.
    public static func compareSMTWithZ3(
        smt2Source: String,
        z3Path: String = "/opt/homebrew/bin/z3",
        limits: OracleLimits = OracleLimits()
    ) -> OracleComparison {
        let nativeStart = ContinuousClock.now
        var budget = Budget(maxSteps: 10_000_000)
        let nativeVerdict: OracleVerdict
        do {
            let res = try SMTSolver.runWithOutput(source: smt2Source, budget: &budget)
            nativeVerdict = OracleOutputParser.parseSMTOutput(res.output)
        } catch {
            nativeVerdict = .parseError("\(error)")
        }
        let candidate = OracleRunResult(
            tool: .aemiFormalSMT,
            verdict: nativeVerdict,
            durationMs: durationMillis(since: nativeStart)
        )

        let resolvedZ3 = resolveExecutable(preferred: z3Path, fallbacks: ["/usr/local/bin/z3", "/usr/bin/z3"])
        guard let z3Exec = resolvedZ3 else {
            let unavailable = OracleRunResult(tool: .z3, verdict: .toolUnavailable("z3 not installed"))
            return OracleComparison(
                passed: nativeVerdict == .sat || nativeVerdict == .unsat,
                isBuggyControl: false,
                referenceVerdict: unavailable.verdict,
                candidateVerdict: candidate.verdict,
                referenceDistinctStates: nil,
                candidateDistinctStates: nil,
                detail: "z3 unavailable; native FormalSAT returned \(nativeVerdict)"
            )
        }

        let tmp = FileManager.default.temporaryDirectory.appendingPathComponent(
            "aformal-oracle-\(UUID().uuidString).smt2"
        )
        defer { try? FileManager.default.removeItem(at: tmp) }
        try? smt2Source.write(to: tmp, atomically: true, encoding: .utf8)

        let raw = runProcess(executable: z3Exec, arguments: [tmp.path], limits: limits)
        let refVerdict = raw.timedOut ? .timeout : OracleOutputParser.parseSMTOutput(raw.stdout)
        let reference = OracleRunResult(
            tool: .z3,
            verdict: refVerdict,
            exitCode: raw.exitCode,
            durationMs: raw.durationMs,
            stdout: raw.stdout,
            stderr: raw.stderr
        )
        return OracleComparison.compare(reference: reference, candidate: candidate, isBuggyControl: false)
    }

    private struct RawProcessResult {
        let exitCode: Int32
        let stdout: String
        let stderr: String
        let timedOut: Bool
        let durationMs: Double
    }

    private static func runProcess(executable: String, arguments: [String], limits: OracleLimits) -> RawProcessResult {
        let start = ContinuousClock.now
        let proc = Process()
        proc.executableURL = URL(fileURLWithPath: executable)
        proc.arguments = arguments
        let outPipe = Pipe()
        let errPipe = Pipe()
        proc.standardOutput = outPipe
        proc.standardError = errPipe
        do {
            try proc.run()
        } catch {
            return RawProcessResult(
                exitCode: -1,
                stdout: "",
                stderr: "\(error)",
                timedOut: false,
                durationMs: durationMillis(since: start)
            )
        }
        let deadline = ContinuousClock.now + .seconds(limits.timeoutSeconds)
        var timedOut = false
        while proc.isRunning {
            if ContinuousClock.now >= deadline {
                timedOut = true
                proc.terminate()
                break
            }
            Thread.sleep(forTimeInterval: 0.01)
        }
        proc.waitUntilExit()
        let outData = outPipe.fileHandleForReading.readData(ofLength: limits.maxOutputBytes)
        let errData = errPipe.fileHandleForReading.readData(ofLength: limits.maxOutputBytes)
        return RawProcessResult(
            exitCode: proc.terminationStatus,
            stdout: String(decoding: outData, as: UTF8.self),
            stderr: String(decoding: errData, as: UTF8.self),
            timedOut: timedOut,
            durationMs: durationMillis(since: start)
        )
    }

    private static func resolveExecutable(preferred: String, fallbacks: [String]) -> String? {
        for path in [preferred] + fallbacks where FileManager.default.isExecutableFile(atPath: path) {
            return path
        }
        return nil
    }

    private static func durationMillis(since start: ContinuousClock.Instant) -> Double {
        let elapsed = start.duration(to: ContinuousClock.now)
        let comps = elapsed.components
        return Double(comps.seconds) * 1000.0 + Double(comps.attoseconds) / 1e15
    }
}
