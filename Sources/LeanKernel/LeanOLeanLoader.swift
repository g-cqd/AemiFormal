public import FormalSupport

/// Strictly iterative multi-module `.olean` dependency loader (ADR-0003).
///
/// Resolves transitive `ModuleData.imports` in topological order across caller-supplied `.olean`
/// search roots using a pure byte-loader closure (no `Foundation` dependency in `LeanKernel`).
public enum LeanOLeanLoader {
    public struct LoadResult: Sendable {
        public let environment: LeanEnvironment
        public let loadedModules: [String]
        public let targetDeclarationRange: Range<Int>
    }

    private enum VisitFrame {
        case enter(moduleName: String)
        case finish(moduleName: String, reader: LeanOLeanReader)
    }

    /// Loads `rootBytes` and all transitive `ModuleData.imports` in topological post-order.
    public static func loadWithImports(
        rootName: String,
        rootBytes: [UInt8],
        resolveImport: (String) throws(LeanError) -> [UInt8],
        budget: inout Budget
    ) throws(LeanError) -> LoadResult {
        var env = LeanEnvironment()
        var loadedModules: [String] = []
        var visited: Set<String> = []
        var inProgress: Set<String> = []

        let rootReader = try LeanOLeanReader(bytes: rootBytes, budget: &budget)
        let rootSummary = try rootReader.inspectModule(budget: &budget)

        var stack: [VisitFrame] = []
        for imp in rootSummary.imports.reversed() {
            stack.append(.enter(moduleName: imp))
        }

        while let frame = stack.popLast() {
            do {
                try budget.consumeSteps(operation: "LeanOLeanLoader.loadWithImports")
                try budget.checkDepth(stack.count, operation: "LeanOLeanLoader.loadWithImports")
            } catch { throw .limit(error) }

            switch frame {
                case .enter(let modName):
                    if visited.contains(modName) { continue }
                    guard inProgress.insert(modName).inserted else {
                        throw .parseError(line: 0, message: "cyclic .olean import detected involving `\(modName)`")
                    }
                    let modBytes = try resolveImport(modName)
                    let reader = try LeanOLeanReader(bytes: modBytes, budget: &budget)
                    let summary = try reader.inspectModule(budget: &budget)
                    stack.append(.finish(moduleName: modName, reader: reader))
                    for imp in summary.imports.reversed() where !visited.contains(imp) {
                        stack.append(.enter(moduleName: imp))
                    }
                case .finish(let modName, let reader):
                    if visited.contains(modName) { continue }
                    try reader.loadInto(environment: &env, budget: &budget)
                    inProgress.remove(modName)
                    visited.insert(modName)
                    loadedModules.append(modName)
            }
        }

        let targetStart = env.declarationOrder.count
        try rootReader.loadInto(environment: &env, budget: &budget)
        loadedModules.append(rootName)
        let targetRange = targetStart ..< env.declarationOrder.count
        return LoadResult(environment: env, loadedModules: loadedModules, targetDeclarationRange: targetRange)
    }

    /// Maps a Lean module name (e.g. `"Init.Data.Nat.Basic"`) to its relative `.olean` path (`"Init/Data/Nat/Basic.olean"`).
    public static func relativePath(for moduleName: String) -> String {
        moduleName.split(separator: ".").joined(separator: "/") + ".olean"
    }
}
