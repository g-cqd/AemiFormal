import Foundation
import Testing

@Suite("Layering Gate (ADR-0011, Roadmap 0046)")
struct LayeringGateTests {
    /// Allowed direct module imports per target (single source of truth for ADR-0011).
    /// Layer 0 kernels (`FormalKernels`, `FormalSupport`, `FormalSAT`) must never import
    /// `Foundation`, TLA+, or Lean targets.
    private static let allowedImports: [String: Set<String>] = [
        "FormalKernels": ["CFormalKernels", "Darwin", "Glibc"],
        "FormalSupport": ["FormalKernels"],
        "FormalStore": ["FormalSupport", "FormalKernels", "Foundation", "Darwin", "Glibc"],
        "FormalPretty": ["FormalSupport"],
        "FormalParsing": ["FormalSupport", "FormalKernels"],
        "FormalSAT": ["FormalSupport"],
        "TLACore": ["FormalSupport", "FormalKernels"],
        "TLC": ["FormalSupport", "FormalKernels", "FormalStore", "TLACore", "Foundation"],
        "Symbolic": ["FormalSupport", "FormalSAT", "TLACore"],
        "PlusCal": ["FormalSupport", "TLACore"],
        "TLAPS": ["FormalSupport", "FormalSAT", "TLACore", "Symbolic"],
        "LeanKernel": ["FormalSupport", "FormalKernels", "AemiJSONEngine"],
        "LeanRuntime": ["FormalSupport", "LeanKernel"],
        "LeanIR": ["FormalSupport", "LeanKernel", "LeanRuntime"],
        "LeanHost": ["FormalSupport", "LeanKernel", "LeanRuntime", "LeanIR"],
        "FormalPlugin": ["FormalSupport", "FormalSAT", "TLACore", "TLC", "Symbolic", "PlusCal", "TLAPS", "LeanKernel"],
        "FormalLSP": [
            "FormalSupport", "FormalSAT", "TLACore", "TLC", "Symbolic", "PlusCal", "TLAPS", "Foundation", "Darwin",
            "Glibc"
        ],
        "FormalOracle": [
            "FormalSupport", "FormalSAT", "TLACore", "TLC", "LeanKernel", "Foundation", "Darwin", "Glibc"
        ],
        "aformal": [
            "FormalSupport", "FormalSAT", "Symbolic", "PlusCal", "TLAPS", "LeanKernel", "LeanRuntime", "LeanIR",
            "LeanHost", "TLACore", "TLC", "FormalPlugin", "FormalLSP", "FormalOracle", "Foundation", "Darwin", "Glibc"
        ]
    ]

    @Test("Every target in Sources/ only imports modules allowed by its ADR-0011 layer")
    func enforceLayeringAcrossAllTargets() throws {
        let root = URL(fileURLWithPath: #filePath)
            .deletingLastPathComponent()
            .deletingLastPathComponent()
            .deletingLastPathComponent()
            .appendingPathComponent("Sources")

        let fm = FileManager.default
        let targetDirs = try fm.contentsOfDirectory(
            at: root,
            includingPropertiesForKeys: [.isDirectoryKey],
            options: [.skipsHiddenFiles]
        )

        var violations: [String] = []
        for dir in targetDirs {
            var isDir: ObjCBool = false
            guard fm.fileExists(atPath: dir.path, isDirectory: &isDir), isDir.boolValue else { continue }
            let targetName = dir.lastPathComponent
            if targetName.hasPrefix("C") { continue }
            guard let allowed = Self.allowedImports[targetName] else {
                violations.append("unregistered target `\(targetName)` in LayeringGateTests.allowedImports")
                continue
            }
            let files = try fm.contentsOfDirectory(at: dir, includingPropertiesForKeys: nil)
                .filter { $0.pathExtension == "swift" }
            for file in files {
                let source = try String(contentsOf: file, encoding: .utf8)
                for imp in Self.extractImports(from: source) where !allowed.contains(imp) {
                    violations.append("\(targetName)/\(file.lastPathComponent): disallowed import `\(imp)`")
                }
            }
        }
        #expect(violations.isEmpty, "Layering violations: \(violations.joined(separator: "; "))")
    }

    @Test("Layering gate catches a synthetic forbidden import violation")
    func syntheticViolationIsDetected() {
        let badSource = """
            internal import FormalSupport
            internal import Foundation
            internal import TLC
            """
        let allowed = Self.allowedImports["FormalSAT"] ?? []
        let disallowed = Self.extractImports(from: badSource).filter { !allowed.contains($0) }
        #expect(disallowed == ["Foundation", "TLC"])
    }

    private static func extractImports(from source: String) -> [String] {
        var result: [String] = []
        for rawLine in source.split(separator: "\n") {
            let line = rawLine.trimmingCharacters(in: .whitespaces)
            let tokens = line.split(separator: " ").map(String.init)
            if tokens.count >= 2, tokens[0] == "import" {
                result.append(tokens[1])
            } else if tokens.count >= 3,
                ["public", "internal", "private", "fileprivate", "package"].contains(tokens[0]),
                tokens[1] == "import"
            {
                result.append(tokens[2])
            }
        }
        return result
    }
}
