// swift-tools-version: 6.4
import PackageDescription

let strictSettings: [SwiftSetting] = [
    .swiftLanguageMode(.v6),
    .treatAllWarnings(as: .error),
    .enableUpcomingFeature("ExistentialAny"),
    .enableUpcomingFeature("InferIsolatedConformances"),
    .enableUpcomingFeature("InternalImportsByDefault"),
    .enableUpcomingFeature("MemberImportVisibility")
]

let kernelSettings: [SwiftSetting] = strictSettings + [.strictMemorySafety()]

let package = Package(
    name: "AemiFormal",
    platforms: [.macOS(.v15)],
    products: [
        .library(name: "FormalKernels", targets: ["FormalKernels"]),
        .library(name: "FormalSupport", targets: ["FormalSupport"]),
        .library(name: "FormalStore", targets: ["FormalStore"]),
        .library(name: "FormalPretty", targets: ["FormalPretty"]),
        .library(name: "FormalParsing", targets: ["FormalParsing"]),
        .library(name: "FormalSAT", targets: ["FormalSAT"]),
        .library(name: "Symbolic", targets: ["Symbolic"]),
        .library(name: "PlusCal", targets: ["PlusCal"]),
        .library(name: "TLAPS", targets: ["TLAPS"]),
        .library(name: "LeanKernel", targets: ["LeanKernel"]),
        .library(name: "LeanRuntime", targets: ["LeanRuntime"]),
        .library(name: "LeanIR", targets: ["LeanIR"]),
        .library(name: "LeanHost", targets: ["LeanHost"]),
        .library(name: "FormalPlugin", targets: ["FormalPlugin"]),
        .library(name: "FormalLSP", targets: ["FormalLSP"]),
        .library(name: "FormalOracle", targets: ["FormalOracle"]),
        .library(name: "TLACore", targets: ["TLACore"]),
        .library(name: "TLC", targets: ["TLC"]),
        .executable(name: "aformal", targets: ["aformal"])
    ],
    dependencies: [
        .package(url: "https://github.com/g-cqd/AemiJSON.git", from: "0.2.12")
    ],
    targets: [
        .target(
            name: "CFormalKernels",
            publicHeadersPath: "include"
        ),
        .target(
            name: "FormalKernels",
            dependencies: ["CFormalKernels"],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "FormalSupport",
            dependencies: ["FormalKernels"],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "FormalStore",
            dependencies: ["FormalSupport", "FormalKernels"],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "FormalPretty",
            dependencies: ["FormalSupport"],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "FormalParsing",
            dependencies: ["FormalSupport", "FormalKernels"],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "FormalSAT",
            dependencies: ["FormalSupport"],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "Symbolic",
            dependencies: ["FormalSupport", "FormalSAT", "TLACore"],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "PlusCal",
            dependencies: ["FormalSupport", "TLACore"],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "TLAPS",
            dependencies: ["FormalSupport", "FormalSAT", "TLACore", "Symbolic"],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "LeanKernel",
            dependencies: [
                "FormalSupport",
                "FormalKernels",
                .product(name: "AemiJSONEngine", package: "AemiJSON")
            ],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "LeanRuntime",
            dependencies: ["FormalSupport", "LeanKernel"],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "LeanIR",
            dependencies: ["FormalSupport", "LeanKernel", "LeanRuntime"],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "LeanHost",
            dependencies: ["FormalSupport", "LeanKernel", "LeanRuntime", "LeanIR"],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "FormalPlugin",
            dependencies: [
                "FormalSupport", "FormalSAT", "TLACore", "TLC", "Symbolic", "PlusCal", "TLAPS", "LeanKernel"
            ],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "FormalLSP",
            dependencies: ["FormalSupport", "FormalSAT", "TLACore", "TLC", "Symbolic", "PlusCal", "TLAPS"],
            swiftSettings: strictSettings
        ),
        .target(
            name: "TLACore",
            dependencies: ["FormalSupport", "FormalKernels"],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "TLC",
            dependencies: ["FormalSupport", "FormalKernels", "FormalStore", "TLACore"],
            swiftSettings: kernelSettings
        ),
        .target(
            name: "FormalOracle",
            dependencies: ["FormalSupport", "FormalSAT", "TLACore", "TLC", "LeanKernel"],
            swiftSettings: strictSettings
        ),
        .executableTarget(
            name: "aformal",
            dependencies: [
                "FormalSupport", "FormalSAT", "Symbolic", "PlusCal", "TLAPS", "LeanKernel", "LeanRuntime", "LeanIR",
                "LeanHost", "FormalPlugin", "FormalLSP", "FormalOracle", "TLACore", "TLC"
            ],
            swiftSettings: strictSettings
        ),
        .testTarget(
            name: "AemiFormalTests",
            dependencies: [
                "FormalKernels", "FormalSupport", "FormalStore", "FormalPretty", "FormalParsing", "FormalSAT",
                "Symbolic", "PlusCal", "TLAPS", "LeanKernel",
                "LeanRuntime", "LeanIR", "LeanHost", "FormalPlugin", "FormalLSP", "FormalOracle", "TLACore", "TLC"
            ],
            swiftSettings: strictSettings
        )
    ]
)
