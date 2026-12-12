public import FormalSupport
public import LeanIR
public import LeanKernel
public import LeanRuntime

/// Unified Lean 4 host session combining the independent CIC kernel (``LeanChecker``),
/// runtime heap (``LeanRuntimeHeap``), IR interpreter (``LeanIRInterpreter``), and pluggable
/// native Swift overrides for incremental replacement & differential testing (Roadmaps 0023 & 0045).
public struct LeanHostSession: Sendable {
    public var environment: LeanEnvironment
    public var irModule: LeanIRModule
    public var heap: LeanRuntimeHeap
    public var nativeOverrides: [String: LeanIRInterpreter.NativeHandler]

    public init(
        environment: LeanEnvironment = LeanEnvironment(),
        irModule: LeanIRModule = LeanIRModule(),
        heap: LeanRuntimeHeap = LeanRuntimeHeap(),
        nativeOverrides: [String: LeanIRInterpreter.NativeHandler] = [:]
    ) {
        self.environment = environment
        self.irModule = irModule
        self.heap = heap
        self.nativeOverrides = nativeOverrides
    }

    /// Registers a native Swift override for `name`, replacing its IR interpretation at runtime.
    public mutating func registerNativeOverride(
        _ name: String,
        handler: @escaping LeanIRInterpreter.NativeHandler
    ) {
        nativeOverrides[name] = handler
    }

    /// Evaluates a compiled Lean IR function inside this host session.
    public mutating func evaluate(
        _ fnName: String,
        args: [LeanValue],
        budget: inout Budget
    ) throws(LeanIRError) -> LeanValue {
        try LeanIRInterpreter.evaluate(
            module: irModule,
            entryName: fnName,
            args: args,
            heap: &heap,
            nativeHandlers: nativeOverrides,
            budget: &budget
        )
    }

    /// Differential test: executes `fnName(args...)` once through the pure IR interpreter (without
    /// the override for `fnName`) and once with the registered native Swift override, returning
    /// whether both produced identical ``LeanValue``s and stdout output.
    public func verifyOverrideEquivalence(
        _ fnName: String,
        args: [LeanValue],
        budget: inout Budget
    ) throws(LeanIRError) -> (matches: Bool, irValue: LeanValue, nativeValue: LeanValue) {
        var irHeap = heap
        var irOverrides = nativeOverrides
        irOverrides.removeValue(forKey: fnName)
        let irVal = try LeanIRInterpreter.evaluate(
            module: irModule,
            entryName: fnName,
            args: args,
            heap: &irHeap,
            nativeHandlers: irOverrides,
            budget: &budget
        )

        var nativeHeap = heap
        let nativeVal = try LeanIRInterpreter.evaluate(
            module: irModule,
            entryName: fnName,
            args: args,
            heap: &nativeHeap,
            nativeHandlers: nativeOverrides,
            budget: &budget
        )
        return (irVal == nativeVal && irHeap.stdoutLines == nativeHeap.stdoutLines, irVal, nativeVal)
    }

    /// Adds and verifies a Lean 4 kernel declaration through the independent ``LeanChecker``
    /// (zero trust in the host runtime or IR interpreter).
    public mutating func checkKernelDeclaration(
        _ decl: LeanDeclaration,
        budget: inout Budget
    ) throws(LeanError) -> LeanChecker.Report {
        try environment.add(decl)
        var checker = LeanChecker(env: environment, budget: budget)
        let report = try checker.checkAll()
        environment = checker.env
        budget = checker.budget
        return report
    }
}
