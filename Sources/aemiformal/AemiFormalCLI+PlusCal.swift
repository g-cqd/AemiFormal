internal import FormalSupport
internal import Foundation
internal import PlusCal
internal import TLACore
internal import TLC

#if canImport(Darwin)
    internal import Darwin
#else
    internal import Glibc
#endif

extension AemiFormalCLI {
    static func runPlusCal(args: [String]) {
        var file: String?
        var shouldCheck = false
        var invariants: [String] = []
        var idx = 0
        while idx < args.count {
            switch args[idx] {
                case "--check":
                    shouldCheck = true
                    idx += 1
                case "--inv":
                    guard idx + 1 < args.count else { fail("missing value for --inv", code: 64) }
                    invariants.append(args[idx + 1])
                    idx += 2
                default:
                    if file == nil { file = args[idx] }
                    idx += 1
            }
        }
        guard let path = file, let text = try? String(contentsOfFile: path, encoding: .utf8) else {
            fail("usage: aemiformal pluscal <file.tla> [--check [--inv NAME]]", code: 64)
        }
        do {
            var budget = Budget(maxSteps: 5_000_000, maxStates: 200_000)
            let tla = try PlusCalTranslator.translateToTLA(text, budget: &budget)
            if !shouldCheck {
                print(tla)
                exit(0)
            }
            let module = try TLAParser.parse(tla, budget: &budget)
            let config = TLAConfig(initName: "Init", nextName: "Next", invariants: invariants)
            let result = try TLCChecker.check(module: module, config: config, budget: &budget)
            print(result.renderTLA())
            exit(result.verdict == .ok ? 0 : 1)
        } catch {
            fail("\(error)", code: 1)
        }
    }
}
