public import FormalSupport
public import TLACore

/// Strictly iterative stack-based bytecode virtual machine for ``TLABytecodeProgram``
/// (ADR-0003: zero recursion, bounded by `Budget`, Roadmap 0009).
public struct TLABytecodeVM: Sendable {
    struct IterFrame {
        let kind: TLABytecodeOp.IterKind
        let localSlot: Int
        let elements: [TLAValue]
        var index: Int
        let endTarget: Int
        var acc: [(TLAValue, TLAValue)]
    }

    var helper: TLAEvaluator
    var valueStack: [TLAValue] = []
    var locals: [TLAValue] = []
    var iterStack: [IterFrame] = []

    public var budget: Budget {
        get { helper.budget }
        set { helper.budget = newValue }
    }

    public init(
        module: TLAModule,
        constants: [String: TLAValue] = [:],
        allowModelValues: Bool = false,
        budget: Budget = Budget()
    ) {
        self.helper = TLAEvaluator(
            module: module,
            constants: constants,
            allowModelValues: allowModelValues,
            budget: budget
        )
        self.valueStack.reserveCapacity(64)
        self.locals.reserveCapacity(16)
        self.iterStack.reserveCapacity(8)
    }

    /// Evaluates compiled `program` against pre-packed dense `stateSlots` (and optional `nextSlots`).
    // swiftlint:disable:next cyclomatic_complexity
    public mutating func evaluate(
        _ program: TLABytecodeProgram,
        stateSlots: [TLAValue?],
        nextSlots: [TLAValue?]? = nil
    ) throws(TLAError) -> TLAValue {
        valueStack.removeAll(keepingCapacity: true)
        iterStack.removeAll(keepingCapacity: true)
        if locals.count < program.localCount {
            locals = [TLAValue](repeating: .bool(false), count: program.localCount)
        }

        var ip = 0
        let code = program.code
        let consts = program.constants

        while TLABytecodeProgram.isValidInstructionPointer(ip, codeCount: code.count) {
            do { try helper.budget.consumeSteps(operation: "TLABytecodeVM.step") } catch { throw .limit(error) }
            let op = code[ip]
            ip += 1

            switch op {
                case .pushConst(let idx):
                    valueStack.append(consts[idx])
                case .loadVar(let slot):
                    guard TLABytecodeProgram.isValidVarSlot(slot, varCount: stateSlots.count),
                        let val = stateSlots[slot]
                    else {
                        throw .evalError("undefined variable `\(program.variableNames[slot])`")
                    }
                    valueStack.append(val)
                case .loadPrimed(let slot):
                    guard let next = nextSlots,
                        TLABytecodeProgram.isValidVarSlot(slot, varCount: next.count),
                        let val = next[slot]
                    else {
                        throw .evalError("primed variable `\(program.variableNames[slot])'` not bound")
                    }
                    valueStack.append(val)
                case .loadLocal(let slot):
                    valueStack.append(locals[slot])
                case .storeLocal(let slot):
                    guard let v = valueStack.popLast() else { throw .evalError("bytecode stack underflow") }
                    locals[slot] = v
                case .pop:
                    _ = valueStack.popLast()
                case .jump(let target):
                    ip = target
                case .jumpIfFalse(let target):
                    guard case .bool(let b) = valueStack.popLast() else {
                        throw .evalError("branch condition must be Bool")
                    }
                    if !b { ip = target }
                case .jumpIfFalseKeep(let target):
                    guard case .bool(let b) = valueStack.last else {
                        throw .evalError("logical AND operand must be Bool")
                    }
                    if !b { ip = target }
                case .jumpIfTrueKeep(let target):
                    guard case .bool(let b) = valueStack.last else {
                        throw .evalError("logical OR operand must be Bool")
                    }
                    if b { ip = target }
                case .halt:
                    guard let result = valueStack.last else { throw .evalError("bytecode program produced no value") }
                    return result
                default:
                    try executeExtended(op, ip: &ip)
            }
        }
        guard let result = valueStack.last else { throw .evalError("bytecode program terminated without value") }
        return result
    }

    /// Convenience wrapper evaluating `program` directly on dictionary states.
    public mutating func evaluate(
        _ program: TLABytecodeProgram,
        state: [String: TLAValue],
        nextState: [String: TLAValue]? = nil
    ) throws(TLAError) -> TLAValue {
        let slots = program.packState(state)
        let nextSlots = nextState.map { program.packState($0) }
        return try evaluate(program, stateSlots: slots, nextSlots: nextSlots)
    }
}
