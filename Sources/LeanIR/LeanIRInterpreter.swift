public import FormalSupport
public import LeanRuntime

/// Strictly iterative Lean 4 IR interpreter with explicit call stack, join points, closures,
/// constructor projection/mutation, and pluggable host overrides (Roadmap 0022).
public enum LeanIRInterpreter {
    /// Custom native Swift override for an IR or extern declaration.
    public typealias NativeHandler =
        @Sendable ([LeanValue], inout LeanRuntimeHeap) throws(LeanRuntimeError) ->
        LeanValue

    struct ExecContext {
        let module: LeanIRModule
        let nativeHandlers: [String: NativeHandler]
    }

    struct CallFrame {
        let decl: LeanIRDecl
        var nodeIndex: Int
        var env: [Int: LeanValue]
        var joinPoints: [Int: (params: [Int], body: Int)]
        let returnTargetVar: Int?
        let returnNextNode: Int?
        let remainingApplyArgs: [LeanValue]
    }

    struct InvokeTarget {
        let fn: String
        let args: [LeanValue]
        let varID: Int
        let next: Int
        let extraArgs: [LeanValue]
    }

    /// @fc:proof realizes smt2:canReuseSlot
    /// @fc:spec requires: refCount >= 0
    /// @fc:spec ensures: implies(result, refCount == 1)
    /// @fc:spec ensures: implies(refCount != 1, !result)
    public static func canReuseSlot(refCount: Int) -> Bool {
        refCount == 1
    }

    /// @fc:proof realizes smt2:canPushFrame
    /// @fc:spec requires: depth >= 0
    /// @fc:spec requires: maxDepth >= 0
    /// @fc:spec ensures: implies(result, depth < maxDepth)
    /// @fc:spec ensures: implies(depth >= maxDepth, !result)
    public static func canPushFrame(depth: Int, maxDepth: Int) -> Bool {
        depth < maxDepth
    }

    /// Evaluates `entryName(args...)` in `module` under an explicit step `budget`.
    public static func evaluate(
        module: LeanIRModule,
        entryName: String,
        args: [LeanValue],
        heap: inout LeanRuntimeHeap,
        nativeHandlers: [String: NativeHandler] = [:],
        budget: inout Budget
    ) throws(LeanIRError) -> LeanValue {
        if let native = nativeHandlers[entryName] {
            do { return try native(args, &heap) } catch { throw .runtime(error) }
        }
        do {
            if let prim = try LeanPrimitives.tryEvaluate(name: entryName, args: args, heap: &heap) {
                return prim
            }
        } catch {
            throw .runtime(error)
        }
        guard let decl = module.decls[entryName] else { throw .unknownFunction(entryName) }
        guard args.count == decl.params.count else {
            throw .arityMismatch(fn: entryName, expected: decl.params.count, got: args.count)
        }

        let ctx = ExecContext(module: module, nativeHandlers: nativeHandlers)
        var env: [Int: LeanValue] = [:]
        for (p, v) in zip(decl.params, args) { env[p] = v }
        var stack: [CallFrame] = [
            CallFrame(
                decl: decl,
                nodeIndex: decl.entry,
                env: env,
                joinPoints: [:],
                returnTargetVar: nil,
                returnNextNode: nil,
                remainingApplyArgs: []
            )
        ]

        while !stack.isEmpty {
            do { try budget.consumeSteps(operation: "leanir.step") } catch { throw .limitExceeded(error) }
            let topIdx = stack.count - 1
            let node = stack[topIdx].decl.nodes[stack[topIdx].nodeIndex]

            switch node {
                case .vdecl(let varID, let expr, let next):
                    try stepVDecl(varID: varID, expr: expr, next: next, ctx: ctx, stack: &stack, heap: &heap)
                case .jdecl(let jpID, let params, let body, let next):
                    stack[topIdx].joinPoints[jpID] = (params, body)
                    stack[topIdx].nodeIndex = next
                case .set(let varID, let index, let arg, let next):
                    try stepSet(varID: varID, index: index, arg: arg, next: next, frame: &stack[topIdx])
                case .sset(let varID, let offset, let valueVar, let size, let next):
                    try stepSSet(
                        varID: varID,
                        offset: offset,
                        valueVar: valueVar,
                        size: size,
                        next: next,
                        frame: &stack[topIdx]
                    )
                case .inc(_, _, let next), .dec(_, _, let next), .del(_, let next):
                    stack[topIdx].nodeIndex = next
                case .caseSwitch(let scrutinee, let alts, let defaultBody):
                    try stepCase(scrutinee: scrutinee, alts: alts, defaultBody: defaultBody, frame: &stack[topIdx])
                case .jmp(let jpID, let args):
                    guard let jp = stack[topIdx].joinPoints[jpID] else { throw .unknownJoinPoint(jpID) }
                    let resolved = try resolveArgs(args, env: stack[topIdx].env)
                    for (p, v) in zip(jp.params, resolved) { stack[topIdx].env[p] = v }
                    stack[topIdx].nodeIndex = jp.body
                case .ret(let arg):
                    let retVal = try resolveArg(arg, env: stack[topIdx].env)
                    if let finished = try unwindReturn(value: retVal, ctx: ctx, stack: &stack, heap: &heap) {
                        return finished
                    }
                case .unreachable:
                    throw .unreachableExecuted(fn: stack[topIdx].decl.name)
            }
        }
        throw .unreachableExecuted(fn: entryName)
    }

    private static func stepSet(
        varID: Int,
        index: Int,
        arg: LeanIRArg,
        next: Int,
        frame: inout CallFrame
    ) throws(LeanIRError) {
        let val = try resolveArg(arg, env: frame.env)
        guard case .ctor(let tag, var fields, let scalars) = frame.env[varID] else {
            throw .runtime(.typeMismatch(expected: "ctor", actual: "other"))
        }
        guard index >= 0 && index < fields.count else {
            throw .runtime(.outOfBounds(index: index, count: fields.count))
        }
        fields[index] = val
        frame.env[varID] = .ctor(tag: tag, fields: fields, scalars: scalars)
        frame.nodeIndex = next
    }

    private static func stepCase(
        scrutinee: Int,
        alts: [LeanIRAlt],
        defaultBody: Int?,
        frame: inout CallFrame
    ) throws(LeanIRError) {
        guard let val = frame.env[scrutinee] else { throw .unknownVariable(scrutinee) }
        let tag = val.objTag
        if let matched = alts.first(where: { $0.tag == tag }) {
            frame.nodeIndex = matched.body
        } else if let def = defaultBody {
            frame.nodeIndex = def
        } else {
            throw .unreachableExecuted(fn: frame.decl.name)
        }
    }

    private static func stepSSet(
        varID: Int,
        offset: Int,
        valueVar: Int,
        size: Int,
        next: Int,
        frame: inout CallFrame
    ) throws(LeanIRError) {
        guard let rawVal = frame.env[valueVar], let scalar = rawVal.asUInt64 else {
            throw .unknownVariable(valueVar)
        }
        guard case .ctor(let tag, let fields, var scalars) = frame.env[varID] else {
            throw .runtime(.typeMismatch(expected: "ctor", actual: "other"))
        }
        if scalars.count < offset + size {
            scalars.append(contentsOf: repeatElement(0, count: offset + size - scalars.count))
        }
        for i in 0 ..< size {
            scalars[offset + i] = UInt8(truncatingIfNeeded: scalar >> (i * 8))
        }
        frame.env[varID] = .ctor(tag: tag, fields: fields, scalars: scalars)
        frame.nodeIndex = next
    }
}
