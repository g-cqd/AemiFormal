internal import TLACore

extension SymbolicEncoder {
    static func stepEval(
        expr: TLAExpr,
        env: [String: EncodedValue],
        depth: Int,
        ctx: inout EncodeContext,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) {
        let req = ctx.request
        switch expr {
            case .bool(let b):
                ctx.stack.append(EncodedValue(termID: builder.boolLit(b), sort: .bool, overflow: nil))
            case .int(let n):
                let w = req.config.bitWidth
                guard fitsSignedBitWidth(Int64(n), width: w) else {
                    throw .unsupportedExpression("integer literal \(n) exceeds signed \(w)-bit range")
                }
                let term = builder.bvSigned(Int64(n), width: w)
                ctx.stack.append(EncodedValue(termID: term, sort: .signedBV(w), overflow: nil))
            case .ident(let name):
                try evalIdent(name, env: env, depth: depth, ctx: &ctx, builder: &builder)
            case .primed(let name):
                guard ctx.varSet.contains(name) else { throw .missingDefinition("\(name)'") }
                let s = req.sorts[name] ?? .signedBV(req.config.bitWidth)
                ctx.stack.append(
                    EncodedValue(termID: builder.stateVar(name, step: req.nextStep), sort: s, overflow: nil)
                )
            case .unchanged(let names):
                try evalUnchanged(names, ctx: &ctx, builder: &builder)
            case .unary(let op, let child):
                ctx.frames.append(.finishUnary(op))
                ctx.frames.append(.eval(exprID: child, env: env, depth: depth))
            case .binary(.mem, let lhs, let rhs):
                try scheduleMembership(
                    operands: (lhs, rhs, false),
                    env: env,
                    depth: depth,
                    ctx: &ctx,
                    builder: &builder
                )
            case .binary(.notMem, let lhs, let rhs):
                try scheduleMembership(
                    operands: (lhs, rhs, true),
                    env: env,
                    depth: depth,
                    ctx: &ctx,
                    builder: &builder
                )
            case .binary(let op, let lhs, let rhs):
                ctx.frames.append(.finishBinary(op))
                ctx.frames.append(.eval(exprID: rhs, env: env, depth: depth))
                ctx.frames.append(.eval(exprID: lhs, env: env, depth: depth))
            default:
                try stepControl(expr: expr, env: env, depth: depth, ctx: &ctx, builder: &builder)
        }
    }

    private static func evalIdent(
        _ name: String,
        env: [String: EncodedValue],
        depth: Int,
        ctx: inout EncodeContext,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) {
        let req = ctx.request
        if let bound = env[name] {
            ctx.stack.append(bound)
        } else if let constant = req.config.constants[name] {
            let w = req.config.bitWidth
            guard fitsSignedBitWidth(Int64(constant), width: w) else {
                throw .unsupportedExpression("constant `\(name)`=\(constant) exceeds signed \(w)-bit range")
            }
            let term = builder.bvSigned(Int64(constant), width: w)
            ctx.stack.append(EncodedValue(termID: term, sort: .signedBV(w), overflow: nil))
        } else if ctx.varSet.contains(name) {
            let s = req.sorts[name] ?? .signedBV(req.config.bitWidth)
            ctx.stack.append(
                EncodedValue(termID: builder.stateVar(name, step: req.currentStep), sort: s, overflow: nil)
            )
        } else if let def = req.module.definitions[name], def.parameters.isEmpty {
            ctx.frames.append(.eval(exprID: def.body, env: env, depth: depth + 1))
        } else {
            throw .missingDefinition(name)
        }
    }

    private static func evalUnchanged(
        _ names: [String],
        ctx: inout EncodeContext,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) {
        let req = ctx.request
        var eqs: [Int] = []
        for n in names {
            guard ctx.varSet.contains(n) else { throw .missingDefinition(n) }
            eqs.append(builder.eq(builder.stateVar(n, step: req.nextStep), builder.stateVar(n, step: req.currentStep)))
        }
        ctx.stack.append(EncodedValue(termID: builder.and(eqs), sort: .bool, overflow: nil))
    }

    private static func stepControl(
        expr: TLAExpr,
        env: [String: EncodedValue],
        depth: Int,
        ctx: inout EncodeContext,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) {
        switch expr {
            case .ifThenElse(let cond, let thenB, let elseB):
                ctx.frames.append(.finishIfThenElse)
                ctx.frames.append(.eval(exprID: elseB, env: env, depth: depth))
                ctx.frames.append(.eval(exprID: thenB, env: env, depth: depth))
                ctx.frames.append(.eval(exprID: cond, env: env, depth: depth))
            case .caseExpr(let arms):
                let hasOther = arms.last?.condition == nil
                ctx.frames.append(.finishCase(armCount: arms.count, hasOther: hasOther))
                for arm in arms.reversed() {
                    ctx.frames.append(.eval(exprID: arm.body, env: env, depth: depth))
                    if let cond = arm.condition { ctx.frames.append(.eval(exprID: cond, env: env, depth: depth)) }
                }
            case .letIn(let name, let value, let body):
                ctx.frames.append(.finishLet(name: name, body: body, env: env, depth: depth))
                ctx.frames.append(.eval(exprID: value, env: env, depth: depth))
            case .call(let name, let args):
                guard let def = ctx.request.module.definitions[name], def.parameters.count == args.count else {
                    throw .missingDefinition(name)
                }
                ctx.frames.append(.finishCall(def: def, env: env, depth: depth))
                for arg in args.reversed() { ctx.frames.append(.eval(exprID: arg, env: env, depth: depth)) }
            case .exists(let v, let dom, let body):
                try scheduleQuant(
                    isForall: false,
                    binding: (v, dom, body),
                    env: env,
                    depth: depth,
                    ctx: &ctx,
                    builder: &builder
                )
            case .forall(let v, let dom, let body):
                try scheduleQuant(
                    isForall: true,
                    binding: (v, dom, body),
                    env: env,
                    depth: depth,
                    ctx: &ctx,
                    builder: &builder
                )
            default:
                throw .unsupportedExpression("\(expr)")
        }
    }

    private static func scheduleMembership(
        operands: (lhs: Int, rhs: Int, negate: Bool),
        env: [String: EncodedValue],
        depth: Int,
        ctx: inout EncodeContext,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) {
        if operands.negate { ctx.frames.append(.finishUnary(.not)) }
        switch ctx.request.module.exprs[operands.rhs] {
            case .ident("BOOLEAN"):
                ctx.stack.append(EncodedValue(termID: builder.boolLit(true), sort: .bool, overflow: nil))
            case .binary(.range, let lo, let hi):
                ctx.frames.append(.finishMemRange)
                ctx.frames.append(.eval(exprID: hi, env: env, depth: depth))
                ctx.frames.append(.eval(exprID: lo, env: env, depth: depth))
                ctx.frames.append(.eval(exprID: operands.lhs, env: env, depth: depth))
            case .setLiteral(let elems):
                ctx.frames.append(.finishMemSet(count: elems.count))
                for e in elems.reversed() { ctx.frames.append(.eval(exprID: e, env: env, depth: depth)) }
                ctx.frames.append(.eval(exprID: operands.lhs, env: env, depth: depth))
            default:
                throw .unsupportedExpression("symbolic membership domain must be BOOLEAN, a..b, or finite set literal")
        }
    }

    private static func scheduleQuant(
        isForall: Bool,
        binding: (variable: String, domain: Int, body: Int),
        env: [String: EncodedValue],
        depth: Int,
        ctx: inout EncodeContext,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) {
        let req = ctx.request
        let values = try finiteDomainValues(
            binding.domain,
            module: req.module,
            config: req.config,
            builder: &builder
        )
        ctx.frames.append(.finishQuant(isForall: isForall, count: values.count))
        for val in values.reversed() {
            var childEnv = env
            childEnv[binding.variable] = val
            ctx.frames.append(.eval(exprID: binding.body, env: childEnv, depth: depth + 1))
        }
    }
}
