import Foundation
import Testing

/// Static guard (Reports #20–#25): Swift `String ==` is Unicode canonical equivalence, which is unsound for
/// Lean names (`"Pé" == "Pe\u{0301}"`). Every comparison between two non-literal name values inside
/// `LeanKernel` must go through `leanExactStringEquals` / `LeanExactName`.
@Suite("LeanKernel name-comparison guard")
struct LeanNameComparisonGuardTests {
    @Test("no raw String ==/!= between two name values in LeanKernel")
    func noRawNameComparisons() throws {
        let root = URL(fileURLWithPath: #filePath)
            .deletingLastPathComponent().deletingLastPathComponent().deletingLastPathComponent()
            .appendingPathComponent("Sources/LeanKernel")
        let files = try FileManager.default.contentsOfDirectory(at: root, includingPropertiesForKeys: nil)
            .filter { $0.pathExtension == "swift" }
        #expect(files.count > 20)
        let pattern = try NSRegularExpression(
            pattern: #"([nN]ame\w*|\bn\b|\bnm\b)\s*(==|!=)\s*[^"\s=]|(==|!=)\s*[A-Za-z_.\[\]]*[nN]ame\b"#
        )
        var offenders: [String] = []
        for file in files {
            let text = try String(contentsOf: file, encoding: .utf8)
            for (idx, line) in text.split(separator: "\n", omittingEmptySubsequences: false).enumerated() {
                let l = String(line)
                if l.contains("leanExact") || l.trimmingCharacters(in: .whitespaces).hasPrefix("//") { continue }
                if (l.contains("constructors ==") || l.contains("levelParams ==")) && !l.contains("leanExact")
                    && !l.contains("== [\"")
                {
                    offenders.append("\(file.lastPathComponent):\(idx + 1): \(l.trimmingCharacters(in: .whitespaces))")
                }
                if l.contains("\"") { continue }  // comparison against an ASCII literal
                let range = NSRange(l.startIndex..., in: l)
                if pattern.firstMatch(in: l, range: range) != nil {
                    offenders.append("\(file.lastPathComponent):\(idx + 1): \(l.trimmingCharacters(in: .whitespaces))")
                }
            }
        }
        #expect(offenders.isEmpty, "raw name comparisons: \(offenders.joined(separator: "\n"))")
    }

    @Test("NFC and NFD spellings are distinct byte-exact names")
    func exactNamesDistinct() {
        let nfc = "P\u{00E9}"
        let nfd = "Pe\u{0301}"
        #expect(nfc == nfd)  // Swift's canonical equivalence: exactly the hazard being guarded
        #expect(!nfc.utf8.elementsEqual(nfd.utf8))
    }
}
