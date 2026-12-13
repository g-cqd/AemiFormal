internal import TLACore

extension TLABytecodeCompiler {
    // swiftlint:disable:next cyclomatic_complexity
    static func processWorkItem(
        _ item: WorkItem,
        state: inout State,
        stack: inout [WorkItem]
    ) throws(TLAError) {
        switch item {
            case .expr(let id, let locals, let activeDefs):
                try compileExpr(id, locals: locals, activeDefs: activeDefs, state: &state, stack: &stack)
            case .emit(let op):
                _ = state.emit(op)
            case .patchJump(let idx):
                state.patch(at: idx, target: state.code.count)
            case .emitElse(let jfIdx, let elseID, let locals, let activeDefs):
                let endJumpIdx = state.emit(.jump(-1))
                state.patch(at: jfIdx, target: state.code.count)
                stack.append(.patchJump(at: endJumpIdx))
                stack.append(.expr(elseID, locals: locals, activeDefs: activeDefs))
            case .emitIfThen(let elseJumpIdx, let thenID, let elseID, let locals, let activeDefs):
                let jfIdx = elseJumpIdx >= 0 ? elseJumpIdx : state.emit(.jumpIfFalse(-1))
                stack.append(.emitElse(elseJumpIndex: jfIdx, elseID: elseID, locals: locals, activeDefs: activeDefs))
                stack.append(.expr(thenID, locals: locals, activeDefs: activeDefs))
            case .emitShortCircuit(let isAnd, let rhsID, let locals, let activeDefs):
                let jIdx = state.emit(isAnd ? .jumpIfFalseKeep(-1) : .jumpIfTrueKeep(-1))
                stack.append(.patchJump(at: jIdx))
                stack.append(.expr(rhsID, locals: locals, activeDefs: activeDefs))
                stack.append(.emit(.pop))
            case .emitImplies(let rhsID, let locals, let activeDefs):
                _ = state.emit(.unary(.not))
                let jIdx = state.emit(.jumpIfTrueKeep(-1))
                stack.append(.patchJump(at: jIdx))
                stack.append(.expr(rhsID, locals: locals, activeDefs: activeDefs))
                stack.append(.emit(.pop))
            case .emitIterBody(let kind, let localSlot, let bodyID, let locals, let activeDefs):
                let beginIdx = state.emit(.iterBegin(kind: kind, localSlot: localSlot, endTarget: -1))
                let bodyStart = state.code.count
                stack.append(.finishIter(beginIndex: beginIdx, bodyStart: bodyStart))
                stack.append(.expr(bodyID, locals: locals, activeDefs: activeDefs))
            case .finishIter(let beginIdx, let bodyStart):
                _ = state.emit(.iterStep(bodyTarget: bodyStart))
                state.patch(at: beginIdx, target: state.code.count)
            case .emitCaseArms(let arms, let endPatches, let locals, let activeDefs):
                try compileCaseArms(
                    arms,
                    endPatches: endPatches,
                    locals: locals,
                    activeDefs: activeDefs,
                    state: &state,
                    stack: &stack
                )
            case .finishCaseArm(let condJumpIdx, let bodyID, let rest, let endPatches, let locals, let activeDefs):
                let jfIdx = condJumpIdx >= 0 ? condJumpIdx : state.emit(.jumpIfFalse(-1))
                stack.append(
                    .emitNextCaseArms(
                        condJumpIndex: jfIdx,
                        rest: rest,
                        endPatches: endPatches,
                        locals: locals,
                        activeDefs: activeDefs
                    )
                )
                stack.append(.expr(bodyID, locals: locals, activeDefs: activeDefs))
            case .emitNextCaseArms(let jfIdx, let rest, var endPatches, let locals, let activeDefs):
                let endJumpIdx = state.emit(.jump(-1))
                endPatches.append(endJumpIdx)
                state.patch(at: jfIdx, target: state.code.count)
                stack.append(.emitCaseArms(rest, endPatches: endPatches, locals: locals, activeDefs: activeDefs))
            case .patchMany(let indices):
                let target = state.code.count
                for idx in indices { state.patch(at: idx, target: target) }
        }
    }

    // swiftlint:disable:next cyclomatic_complexity function_body_length
    static func compileExpr(
        _ id: Int,
        locals: [String: Int],
        activeDefs: Set<String>,
        state: inout State,
        stack: inout [WorkItem]
    ) throws(TLAError) {
        guard id >= 0, id < state.module.exprs.count else { throw .evalError("invalid expression id \(id)") }
        switch state.module.exprs[id] {
            case .bool(let b):
                _ = state.emit(.pushConst(state.intern(.bool(b))))
            case .int(let n):
                _ = state.emit(.pushConst(state.intern(.int(n))))
            case .string(let s):
                _ = state.emit(.pushConst(state.intern(.string(s))))
            case .ident(let name):
                try compileIdent(name, locals: locals, activeDefs: activeDefs, state: &state, stack: &stack)
            case .primed(let name):
                guard let slot = state.varSlots[name] else {
                    throw .evalError("primed variable `\(name)'` is not a declared VARIABLE")
                }
                _ = state.emit(.loadPrimed(slot))
            case .unary(let op, let inner):
                stack.append(.emit(.unary(op)))
                stack.append(.expr(inner, locals: locals, activeDefs: activeDefs))
            case .binary(let op, let lhs, let rhs):
                compileBinary(op, lhs: lhs, rhs: rhs, locals: locals, activeDefs: activeDefs, stack: &stack)
            case .ifThenElse(let cond, let thenE, let elseE):
                stack.append(
                    .emitIfThen(
                        elseJumpIndex: -1,
                        thenID: thenE,
                        elseID: elseE,
                        locals: locals,
                        activeDefs: activeDefs
                    )
                )
                stack.append(.expr(cond, locals: locals, activeDefs: activeDefs))
            case .letIn(let name, let rhs, let body):
                let slot = state.allocLocal()
                var innerLocals = locals
                innerLocals[name] = slot
                stack.append(.expr(body, locals: innerLocals, activeDefs: activeDefs))
                stack.append(.emit(.storeLocal(slot)))
                stack.append(.expr(rhs, locals: locals, activeDefs: activeDefs))
            case .caseExpr(let arms):
                try compileCaseArms(
                    arms,
                    endPatches: [],
                    locals: locals,
                    activeDefs: activeDefs,
                    state: &state,
                    stack: &stack
                )
            case .setLiteral(let elems):
                stack.append(.emit(.makeSet(elems.count)))
                for elem in elems.reversed() { stack.append(.expr(elem, locals: locals, activeDefs: activeDefs)) }
            case .tupleLiteral(let elems):
                stack.append(.emit(.makeTuple(elems.count)))
                for elem in elems.reversed() { stack.append(.expr(elem, locals: locals, activeDefs: activeDefs)) }
            case .recordLiteral(let fields):
                stack.append(.emit(.makeRecord(fields.map(\.key))))
                for field in fields.reversed() {
                    stack.append(.expr(field.expr, locals: locals, activeDefs: activeDefs))
                }
            case .funcSet(let dom, let cod):
                stack.append(.emit(.makeFuncSet))
                stack.append(.expr(cod, locals: locals, activeDefs: activeDefs))
                stack.append(.expr(dom, locals: locals, activeDefs: activeDefs))
            case .funcApply(let fn, let arg):
                stack.append(.emit(.funcApply))
                stack.append(.expr(arg, locals: locals, activeDefs: activeDefs))
                stack.append(.expr(fn, locals: locals, activeDefs: activeDefs))
            case .funcExcept(let base, let key, let val):
                stack.append(.emit(.funcExcept))
                stack.append(.expr(val, locals: locals, activeDefs: activeDefs))
                stack.append(.expr(key, locals: locals, activeDefs: activeDefs))
                stack.append(.expr(base, locals: locals, activeDefs: activeDefs))
            case .fieldAccess(let base, let field):
                stack.append(.emit(.fieldAccess(field)))
                stack.append(.expr(base, locals: locals, activeDefs: activeDefs))
            case .exists(let v, let dom, let body):
                compileIter(
                    .exists,
                    variable: v,
                    dom: dom,
                    body: body,
                    locals: locals,
                    activeDefs: activeDefs,
                    state: &state,
                    stack: &stack
                )
            case .forall(let v, let dom, let body):
                compileIter(
                    .forall,
                    variable: v,
                    dom: dom,
                    body: body,
                    locals: locals,
                    activeDefs: activeDefs,
                    state: &state,
                    stack: &stack
                )
            case .choose(let v, let dom, let body):
                compileIter(
                    .choose,
                    variable: v,
                    dom: dom,
                    body: body,
                    locals: locals,
                    activeDefs: activeDefs,
                    state: &state,
                    stack: &stack
                )
            case .setFilter(let v, let dom, let body):
                compileIter(
                    .setFilter,
                    variable: v,
                    dom: dom,
                    body: body,
                    locals: locals,
                    activeDefs: activeDefs,
                    state: &state,
                    stack: &stack
                )
            case .funcLiteral(let v, let dom, let body):
                compileIter(
                    .funcBuild,
                    variable: v,
                    dom: dom,
                    body: body,
                    locals: locals,
                    activeDefs: activeDefs,
                    state: &state,
                    stack: &stack
                )
            case .call(let name, let args):
                try compileCall(
                    name: name,
                    args: args,
                    locals: locals,
                    activeDefs: activeDefs,
                    state: &state,
                    stack: &stack
                )
            case .unchanged(let names):
                try compileUnchanged(names, state: &state)
            case .boxAction:
                throw .evalError("temporal action formula [A]_v is not valid in state expression")
        }
    }
}
