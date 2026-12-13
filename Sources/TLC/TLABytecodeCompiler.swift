public import FormalSupport
public import TLACore

/// Strictly iterative compiler lowering `TLAModule` expressions into ``TLABytecodeProgram``
/// (ADR-0003: zero recursion, bounded by `Budget`, Roadmap 0009).
public enum TLABytecodeCompiler {
    enum WorkItem {
        case expr(Int, locals: [String: Int], activeDefs: Set<String>)
        case emit(TLABytecodeOp)
        case patchJump(at: Int)
        case emitElse(elseJumpIndex: Int, elseID: Int, locals: [String: Int], activeDefs: Set<String>)
        case emitIfThen(elseJumpIndex: Int, thenID: Int, elseID: Int, locals: [String: Int], activeDefs: Set<String>)
        case emitShortCircuit(
            isAnd: Bool,
            rhsID: Int,
            locals: [String: Int],
            activeDefs: Set<String>
        )
        case emitImplies(rhsID: Int, locals: [String: Int], activeDefs: Set<String>)
        case emitIterBody(
            kind: TLABytecodeOp.IterKind,
            localSlot: Int,
            bodyID: Int,
            locals: [String: Int],
            activeDefs: Set<String>
        )
        case finishIter(beginIndex: Int, bodyStart: Int)
        case emitCaseArms([TLAExpr.CaseArm], endPatches: [Int], locals: [String: Int], activeDefs: Set<String>)
        case finishCaseArm(
            condJumpIndex: Int,
            bodyID: Int,
            rest: [TLAExpr.CaseArm],
            endPatches: [Int],
            locals: [String: Int],
            activeDefs: Set<String>
        )
        case emitNextCaseArms(
            condJumpIndex: Int,
            rest: [TLAExpr.CaseArm],
            endPatches: [Int],
            locals: [String: Int],
            activeDefs: Set<String>
        )
        case patchMany([Int])
    }

    struct State {
        let module: TLAModule
        let constants: [String: TLAValue]
        let allowModelValues: Bool
        let varSlots: [String: Int]
        var code: [TLABytecodeOp] = []
        var constPool: [TLAValue] = []
        var constIndex: [TLAValue: Int] = [:]
        var nextLocalSlot = 0

        mutating func intern(_ value: TLAValue) -> Int {
            if let existing = constIndex[value] { return existing }
            let idx = constPool.count
            constPool.append(value)
            constIndex[value] = idx
            return idx
        }

        mutating func allocLocal() -> Int {
            let slot = nextLocalSlot
            nextLocalSlot += 1
            return slot
        }

        mutating func emit(_ op: TLABytecodeOp) -> Int {
            let idx = code.count
            code.append(op)
            return idx
        }

        mutating func patch(at index: Int, target: Int) {
            switch code[index] {
                case .jump: code[index] = .jump(target)
                case .jumpIfFalse: code[index] = .jumpIfFalse(target)
                case .jumpIfFalseKeep: code[index] = .jumpIfFalseKeep(target)
                case .jumpIfTrueKeep: code[index] = .jumpIfTrueKeep(target)
                case .iterBegin(let kind, let slot, _):
                    code[index] = .iterBegin(kind: kind, localSlot: slot, endTarget: target)
                default: break
            }
        }
    }

    /// Compiles `exprID` inside `module` to linear bytecode.
    public static func compile(
        exprID: Int,
        in module: TLAModule,
        constants: [String: TLAValue] = [:],
        allowModelValues: Bool = false,
        budget: inout Budget
    ) throws(TLAError) -> TLABytecodeProgram {
        var varSlots: [String: Int] = [:]
        varSlots.reserveCapacity(module.variables.count)
        for (idx, name) in module.variables.enumerated() {
            varSlots[name] = idx
        }
        var state = State(
            module: module,
            constants: constants,
            allowModelValues: allowModelValues,
            varSlots: varSlots
        )
        var stack: [WorkItem] = [.expr(exprID, locals: [:], activeDefs: [])]

        while let item = stack.popLast() {
            do {
                try budget.consumeSteps(operation: "TLABytecodeCompiler.compile")
                try budget.checkDepth(stack.count, operation: "TLABytecodeCompiler.compile")
            } catch { throw .limit(error) }
            try processWorkItem(item, state: &state, stack: &stack)
        }
        _ = state.emit(.halt)
        return TLABytecodeProgram(
            code: state.code,
            constants: state.constPool,
            variableNames: module.variables,
            variableSlots: varSlots,
            localCount: state.nextLocalSlot
        )
    }
}
