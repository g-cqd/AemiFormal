internal import FormalOracle
internal import Foundation

extension AemiFormalCLI {
    static func runOracle(args: [String]) {
        guard args.count >= 3, args[0] == "tlc" else {
            fail("usage: aemiformal oracle tlc <spec.tla> <spec.cfg> [--tla2tools <jar>] [--java <path>]", code: 64)
        }
        let specPath = args[1]
        let cfgPath = args[2]
        var jarPath: String?
        var javaPath = "/usr/bin/java"
        var idx = 3
        while idx < args.count {
            switch args[idx] {
                case "--tla2tools":
                    guard idx + 1 < args.count else { fail("oracle: missing path after --tla2tools", code: 64) }
                    jarPath = args[idx + 1]
                    idx += 2
                case "--java":
                    guard idx + 1 < args.count else { fail("oracle: missing path after --java", code: 64) }
                    javaPath = args[idx + 1]
                    idx += 2
                default:
                    fail("oracle: unexpected argument `\(args[idx])`", code: 64)
            }
        }
        let isBuggy = OracleOutputParser.isBuggyControl(configPath: cfgPath)
        let result: OracleRunResult
        if let jarPath {
            result = OracleRunner.runJavaTLC(
                specPath: specPath,
                cfgPath: cfgPath,
                tla2toolsJar: jarPath,
                javaPath: javaPath
            )
        } else {
            guard let specText = try? String(contentsOfFile: specPath, encoding: .utf8),
                let cfgText = try? String(contentsOfFile: cfgPath, encoding: .utf8)
            else {
                fail("oracle: unable to read spec or cfg file", code: 66)
            }
            result = OracleRunner.runNativeTLC(specText: specText, cfgText: cfgText)
        }
        print(
            "oracle tool=\(result.tool.rawValue) verdict=\(result.verdict) "
                + "distinctStates=\(result.distinctStates.map(String.init) ?? "n/a") "
                + "buggyControl=\(isBuggy)"
        )
        if isBuggy {
            if !result.verdict.isViolation {
                fail("oracle: .buggy.cfg control did not fail as required", code: 1)
            }
        } else if result.verdict != .ok {
            fail("oracle: verification failed with \(result.verdict)", code: 1)
        }
    }
}
