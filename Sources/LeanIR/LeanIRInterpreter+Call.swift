internal import LeanRuntime

extension LeanIRInterpreter {
    static func stepVDecl(
        varID: Int,
        expr: LeanIRExpr,
        next: Int,
        ctx: ExecContext,
        stack: inout [CallFrame],
        heap: inout LeanRuntimeHeap
    ) throws(LeanIRError) {
        let topIdx = stack.count - 1
        let env = stack[topIdx].env

        switch expr {
            case .lit(let lit):
                let val: LeanValue =
                    switch lit {
                        case .nat(let n): .nat(n)
                        case .string(let s): .string(s)
                        case .scalar(let u): .scalar(u)
                    }
                stack[topIdx].env[varID] = val
                stack[topIdx].nodeIndex = next
            case .ctor(let tag, let args, let scalarSize), .reuse(_, let tag, let args, let scalarSize):
                let fields = try resolveArgs(args, env: env)
                stack[topIdx].env[varID] = .ctor(
                    tag: tag,
                    fields: fields,
                    scalars: Array(repeating: 0, count: scalarSize)
                )
                stack[topIdx].nodeIndex = next
            case .proj(let index, let srcVar):
                guard let val = env[srcVar] else { throw .unknownVariable(srcVar) }
                guard case .ctor(_, let fields, _) = val else {
                    throw .runtime(.typeMismatch(expected: "ctor", actual: val.kindName))
                }
                guard index >= 0 && index < fields.count else {
                    throw .runtime(.outOfBounds(index: index, count: fields.count))
                }
                stack[topIdx].env[varID] = fields[index]
                stack[topIdx].nodeIndex = next
            case .sproj(let offset, let size, let srcVar):
                guard let val = env[srcVar] else { throw .unknownVariable(srcVar) }
                guard case .ctor(_, _, let scalars) = val else {
                    throw .runtime(.typeMismatch(expected: "ctor", actual: val.kindName))
                }
                var out: UInt64 = 0
                for i in 0 ..< min(size, 8) where offset + i < scalars.count {
                    out |= UInt64(scalars[offset + i]) << (i * 8)
                }
                stack[topIdx].env[varID] = .scalar(out)
                stack[topIdx].nodeIndex = next
            case .box(let v), .unbox(let v), .reset(let v):
                guard let val = env[v] else { throw .unknownVariable(v) }
                stack[topIdx].env[varID] = val
                stack[topIdx].nodeIndex = next
            case .isShared:
                stack[topIdx].env[varID] = .boolFalse
                stack[topIdx].nodeIndex = next
            case .pap(let fn, let args):
                let captured = try resolveArgs(args, env: env)
                let arity = ctx.module.decls[fn]?.params.count ?? (captured.count + 1)
                stack[topIdx].env[varID] = .closure(fn: fn, arity: arity, captured: captured)
                stack[topIdx].nodeIndex = next
            case .fap(let fn, let args):
                let target = InvokeTarget(
                    fn: fn,
                    args: try resolveArgs(args, env: env),
                    varID: varID,
                    next: next,
                    extraArgs: []
                )
                try invokeFunction(target, ctx: ctx, stack: &stack, heap: &heap)
            case .ap(let fnVar, let args):
                try stepApply(
                    ApplyTarget(fnVar: fnVar, args: args, varID: varID, next: next),
                    ctx: ctx,
                    stack: &stack,
                    heap: &heap
                )
        }
    }

    private struct ApplyTarget {
        let fnVar: Int
        let args: [LeanIRArg]
        let varID: Int
        let next: Int
    }

    private static func stepApply(
        _ req: ApplyTarget,
        ctx: ExecContext,
        stack: inout [CallFrame],
        heap: inout LeanRuntimeHeap
    ) throws(LeanIRError) {
        let topIdx = stack.count - 1
        let env = stack[topIdx].env
        guard let fnVal = env[req.fnVar] else { throw .unknownVariable(req.fnVar) }
        guard case .closure(let fn, let arity, let captured) = fnVal else {
            throw .runtime(.typeMismatch(expected: "closure", actual: fnVal.kindName))
        }
        let applied = captured + (try resolveArgs(req.args, env: env))
        if applied.count < arity {
            stack[topIdx].env[req.varID] = .closure(fn: fn, arity: arity, captured: applied)
            stack[topIdx].nodeIndex = req.next
            return
        }
        let target = InvokeTarget(
            fn: fn,
            args: Array(applied.prefix(arity)),
            varID: req.varID,
            next: req.next,
            extraArgs: Array(applied.dropFirst(arity))
        )
        try invokeFunction(target, ctx: ctx, stack: &stack, heap: &heap)
    }

    static func invokeFunction(
        _ target: InvokeTarget,
        ctx: ExecContext,
        stack: inout [CallFrame],
        heap: inout LeanRuntimeHeap
    ) throws(LeanIRError) {
        let topIdx = stack.count - 1
        if let native = ctx.nativeHandlers[target.fn] {
            let res: LeanValue
            do { res = try native(target.args, &heap) } catch { throw .runtime(error) }
            stack[topIdx].env[target.varID] = res
            stack[topIdx].nodeIndex = target.next
            return
        }
        do {
            if let prim = try LeanPrimitives.tryEvaluate(name: target.fn, args: target.args, heap: &heap) {
                stack[topIdx].env[target.varID] = prim
                stack[topIdx].nodeIndex = target.next
                return
            }
        } catch {
            throw .runtime(error)
        }
        guard let decl = ctx.module.decls[target.fn] else { throw .unknownFunction(target.fn) }
        guard target.args.count == decl.params.count else {
            throw .arityMismatch(fn: target.fn, expected: decl.params.count, got: target.args.count)
        }
        var childEnv: [Int: LeanValue] = [:]
        for (p, v) in zip(decl.params, target.args) { childEnv[p] = v }

        // Tail-call elimination when next instruction directly returns `varID`.
        if target.extraArgs.isEmpty,
            case .ret(.variable(let retV)) = stack[topIdx].decl.nodes[target.next],
            retV == target.varID
        {
            let parentTarget = stack[topIdx].returnTargetVar
            let parentNext = stack[topIdx].returnNextNode
            let parentExtra = stack[topIdx].remainingApplyArgs
            stack[topIdx] = CallFrame(
                decl: decl,
                nodeIndex: decl.entry,
                env: childEnv,
                joinPoints: [:],
                returnTargetVar: parentTarget,
                returnNextNode: parentNext,
                remainingApplyArgs: parentExtra
            )
            return
        }
        stack.append(
            CallFrame(
                decl: decl,
                nodeIndex: decl.entry,
                env: childEnv,
                joinPoints: [:],
                returnTargetVar: target.varID,
                returnNextNode: target.next,
                remainingApplyArgs: target.extraArgs
            )
        )
    }

    static func unwindReturn(
        value: LeanValue,
        ctx: ExecContext,
        stack: inout [CallFrame],
        heap: inout LeanRuntimeHeap
    ) throws(LeanIRError) -> LeanValue? {
        let finished = stack.removeLast()
        guard !stack.isEmpty, let targetVar = finished.returnTargetVar, let nextNode = finished.returnNextNode else {
            return value
        }
        if !finished.remainingApplyArgs.isEmpty {
            guard case .closure(let fn, let arity, let captured) = value else {
                throw .runtime(.typeMismatch(expected: "closure", actual: value.kindName))
            }
            let combined = captured + finished.remainingApplyArgs
            if combined.count < arity {
                stack[stack.count - 1].env[targetVar] = .closure(fn: fn, arity: arity, captured: combined)
                stack[stack.count - 1].nodeIndex = nextNode
            } else {
                let target = InvokeTarget(
                    fn: fn,
                    args: Array(combined.prefix(arity)),
                    varID: targetVar,
                    next: nextNode,
                    extraArgs: Array(combined.dropFirst(arity))
                )
                try invokeFunction(target, ctx: ctx, stack: &stack, heap: &heap)
            }
            return nil
        }
        stack[stack.count - 1].env[targetVar] = value
        stack[stack.count - 1].nodeIndex = nextNode
        return nil
    }

    static func resolveArg(_ arg: LeanIRArg, env: [Int: LeanValue]) throws(LeanIRError) -> LeanValue {
        switch arg {
            case .irrelevant: return .unit
            case .variable(let id):
                guard let v = env[id] else { throw .unknownVariable(id) }
                return v
        }
    }

    static func resolveArgs(_ args: [LeanIRArg], env: [Int: LeanValue]) throws(LeanIRError) -> [LeanValue] {
        var out: [LeanValue] = []
        out.reserveCapacity(args.count)
        for a in args { out.append(try resolveArg(a, env: env)) }
        return out
    }
}
