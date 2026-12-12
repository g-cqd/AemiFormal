internal import TLACore

extension TLABytecodeCompiler {
    static func compileBinary(
        _ op: TLAExpr.BinaryOp,
        lhs: Int,
        rhs: Int,
        locals: [String: Int],
        activeDefs: Set<String>,
        stack: inout [WorkItem]
    ) {
        switch op {
            case .and:
                stack.append(.emitShortCircuit(isAnd: true, rhsID: rhs, locals: locals, activeDefs: activeDefs))
                stack.append(.expr(lhs, locals: locals, activeDefs: activeDefs))
            case .or:
                stack.append(.emitShortCircuit(isAnd: false, rhsID: rhs, locals: locals, activeDefs: activeDefs))
                stack.append(.expr(lhs, locals: locals, activeDefs: activeDefs))
            case .implies:
                stack.append(.emitImplies(rhsID: rhs, locals: locals, activeDefs: activeDefs))
                stack.append(.expr(lhs, locals: locals, activeDefs: activeDefs))
            default:
                stack.append(.emit(.binary(op)))
                stack.append(.expr(rhs, locals: locals, activeDefs: activeDefs))
                stack.append(.expr(lhs, locals: locals, activeDefs: activeDefs))
        }
    }

    static func compileIdent(
        _ name: String,
        locals: [String: Int],
        activeDefs: Set<String>,
        state: inout State,
        stack: inout [WorkItem]
    ) throws(TLAError) {
        if let localSlot = locals[name] {
            _ = state.emit(.loadLocal(localSlot))
        } else if let varSlot = state.varSlots[name] {
            _ = state.emit(.loadVar(varSlot))
        } else if let c = state.constants[name] {
            _ = state.emit(.pushConst(state.intern(c)))
        } else if name == "BOOLEAN" {
            _ = state.emit(.pushConst(state.intern(.set([.bool(false), .bool(true)]))))
        } else if let def = state.module.definitions[name], def.parameters.isEmpty {
            guard !activeDefs.contains(name) else {
                throw .evalError("cyclic operator definition `\(name)`")
            }
            var nextActive = activeDefs
            nextActive.insert(name)
            stack.append(.expr(def.body, locals: locals, activeDefs: nextActive))
        } else if state.allowModelValues {
            _ = state.emit(.pushConst(state.intern(.string(name))))
        } else {
            throw .evalError("undefined identifier `\(name)`")
        }
    }

    // swiftlint:disable:next function_parameter_count
    static func compileIter(
        _ kind: TLABytecodeOp.IterKind,
        variable: String,
        dom: Int,
        body: Int,
        locals: [String: Int],
        activeDefs: Set<String>,
        state: inout State,
        stack: inout [WorkItem]
    ) {
        let slot = state.allocLocal()
        var innerLocals = locals
        innerLocals[variable] = slot
        stack.append(
            .emitIterBody(kind: kind, localSlot: slot, bodyID: body, locals: innerLocals, activeDefs: activeDefs)
        )
        stack.append(.expr(dom, locals: locals, activeDefs: activeDefs))
    }

    static func compileCall(
        name: String,
        args: [Int],
        locals: [String: Int],
        activeDefs: Set<String>,
        state: inout State,
        stack: inout [WorkItem]
    ) throws(TLAError) {
        if let def = state.module.definitions[name] {
            guard def.parameters.count == args.count else {
                throw .evalError("operator `\(name)` expects \(def.parameters.count) arg(s), got \(args.count)")
            }
            guard !activeDefs.contains(name) else {
                throw .evalError("cyclic operator call `\(name)`")
            }
            var innerLocals = locals
            var paramSlots: [Int] = []
            for param in def.parameters {
                let slot = state.allocLocal()
                innerLocals[param] = slot
                paramSlots.append(slot)
            }
            var nextActive = activeDefs
            nextActive.insert(name)
            stack.append(.expr(def.body, locals: innerLocals, activeDefs: nextActive))
            for idx in (0 ..< args.count).reversed() {
                stack.append(.emit(.storeLocal(paramSlots[idx])))
                stack.append(.expr(args[idx], locals: locals, activeDefs: activeDefs))
            }
        } else {
            stack.append(.emit(.callBuiltin(name: name, argCount: args.count)))
            for arg in args.reversed() { stack.append(.expr(arg, locals: locals, activeDefs: activeDefs)) }
        }
    }

    static func compileCaseArms(
        _ arms: [TLAExpr.CaseArm],
        endPatches: [Int],
        locals: [String: Int],
        activeDefs: Set<String>,
        state: inout State,
        stack: inout [WorkItem]
    ) throws(TLAError) {
        guard let first = arms.first else {
            _ = state.emit(.evalError("no CASE arm matched"))
            if !endPatches.isEmpty { stack.append(.patchMany(endPatches)) }
            return
        }
        let rest = Array(arms.dropFirst())
        if let cond = first.condition {
            stack.append(
                .finishCaseArm(
                    condJumpIndex: -1,
                    bodyID: first.body,
                    rest: rest,
                    endPatches: endPatches,
                    locals: locals,
                    activeDefs: activeDefs
                )
            )
            stack.append(.expr(cond, locals: locals, activeDefs: activeDefs))
        } else {
            if !endPatches.isEmpty { stack.append(.patchMany(endPatches)) }
            stack.append(.expr(first.body, locals: locals, activeDefs: activeDefs))
        }
    }

    static func compileUnchanged(_ names: [String], state: inout State) throws(TLAError) {
        if names.isEmpty {
            _ = state.emit(.pushConst(state.intern(.bool(true))))
            return
        }
        for (idx, name) in names.enumerated() {
            guard let slot = state.varSlots[name] else {
                throw .evalError("UNCHANGED variable `\(name)` is not a declared VARIABLE")
            }
            _ = state.emit(.loadPrimed(slot))
            _ = state.emit(.loadVar(slot))
            _ = state.emit(.binary(.eq))
            if idx > 0 { _ = state.emit(.binary(.and)) }
        }
    }
}
