internal import FormalSAT
internal import FormalSupport
internal import Foundation

#if canImport(Darwin)
    internal import Darwin
#else
    internal import Glibc
#endif

extension AemiFormalCLI {
    static func runSMTCheck(args: [String]) {
        var jsonOutput = false
        var positional: [String] = []
        for arg in args {
            if arg == "--json" {
                jsonOutput = true
            } else {
                positional.append(arg)
            }
        }
        guard positional.count == 1 else {
            fail("usage: aemiformal smt-check <file.smt2> [--json]", code: 64)
        }
        guard let source = try? String(contentsOfFile: positional[0], encoding: .utf8) else {
            fail("cannot read SMT-LIB2 file `\(positional[0])`", code: 66)
        }
        do {
            var budget = Budget(maxSteps: 50_000_000, maxNodes: 5_000_000)
            let results = try SMTSolver.run(source: source, budget: &budget)
            if jsonOutput {
                let items = results.map { "\"\($0.rawValue)\"" }.joined(separator: ",")
                print("{\"results\":[\(items)]}")
            } else {
                for r in results { print(r.rawValue) }
            }
            exit(0)
        } catch {
            fail("\(error)", code: 1)
        }
    }
}
