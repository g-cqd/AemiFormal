/// Compiled, flat linear bytecode representation of a TLA+ expression (Roadmap 0009).
///
/// Variables are resolved at compile time to dense integer slot indices `0 ..< variableNames.count`
/// so the VM executes without per-access dictionary lookups or AST frame allocations.
public struct TLABytecodeProgram: Equatable, Sendable {
    public let code: [TLABytecodeOp]
    public let constants: [TLAValue]
    public let variableNames: [String]
    public let variableSlots: [String: Int]
    public let localCount: Int

    public init(
        code: [TLABytecodeOp],
        constants: [TLAValue],
        variableNames: [String],
        variableSlots: [String: Int],
        localCount: Int
    ) {
        self.code = code
        self.constants = constants
        self.variableNames = variableNames
        self.variableSlots = variableSlots
        self.localCount = localCount
    }

    /// Packs a `TLAState` dictionary into a dense slot array matching `variableSlots`.
    public func packState(_ state: [String: TLAValue]) -> [TLAValue?] {
        var slots = [TLAValue?](repeating: nil, count: variableNames.count)
        for (idx, name) in variableNames.enumerated() {
            slots[idx] = state[name]
        }
        return slots
    }

    /// @fc:proof realizes smt2:isValidInstructionPointer
    /// @fc:spec requires: codeCount >= 0
    /// @fc:spec ensures: implies(result, ip >= 0 && ip < codeCount)
    /// @fc:spec ensures: implies(ip < 0 || ip >= codeCount, !result)
    public static func isValidInstructionPointer(_ ip: Int, codeCount: Int) -> Bool {
        ip >= 0 && ip < codeCount
    }

    /// @fc:proof realizes smt2:isValidVarSlot
    /// @fc:spec requires: varCount >= 0
    /// @fc:spec ensures: implies(result, slot >= 0 && slot < varCount)
    /// @fc:spec ensures: implies(slot < 0 || slot >= varCount, !result)
    public static func isValidVarSlot(_ slot: Int, varCount: Int) -> Bool {
        slot >= 0 && slot < varCount
    }
}
