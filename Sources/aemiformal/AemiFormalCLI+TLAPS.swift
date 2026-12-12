internal import FormalSupport
internal import Foundation
internal import TLAPS

#if canImport(Darwin)
    internal import Darwin
#else
    internal import Glibc
#endif

extension AemiFormalCLI {
    static func runTLAPS(args: [String]) {
        var path: String?
        var bitWidth = 16
        var idx = 0
        while idx < args.count {
            switch args[idx] {
                case "--bits":
                    bitWidth = parsePositiveInt(args, at: idx + 1, flag: "--bits")
                    idx += 2
                default:
                    if path == nil {
                        path = args[idx]
                    } else {
                        fail("tlaps: unexpected argument `\(args[idx])`", code: 64)
                    }
                    idx += 1
            }
        }
        guard let path else {
            fail("usage: aemiformal tlaps <spec.tla> [--bits N]", code: 64)
        }
        do {
            let source = try String(contentsOfFile: path, encoding: .utf8)
            var budget = Budget(maxSteps: 5_000_000)
            let report = try TLAPSChecker.check(source: source, bitWidth: bitWidth, budget: &budget)
            for entry in report.entries {
                switch entry.status {
                    case .proved:
                        print("PROVED  \(entry.obligation.theoremName) \(entry.obligation.stepRef)")
                    case .omitted:
                        print("OMITTED \(entry.obligation.theoremName) \(entry.obligation.stepRef)")
                    case .failed(let cex):
                        print("FAILED  \(entry.obligation.theoremName) \(entry.obligation.stepRef) cex=\(cex)")
                }
            }
            print("Summary: \(report.provedCount) proved, \(report.omittedCount) omitted, \(report.failedCount) failed")
            exit(report.failedCount == 0 && report.omittedCount == 0 ? 0 : 1)
        } catch {
            fail("tlaps error: \(error)", code: 2)
        }
    }
}
