internal import FormalSAT
public import FormalSupport
public import TLACore

/// Iteratively compiles a TLA+ expression in a ``TLAModule`` into ``SMTTerm``s over
/// ``SymbolicTermBuilder`` at `(currentStep, nextStep)` (zero recursion, ADR-0003).
public enum SymbolicEncoder {
    public struct Request: Sendable {
        public let exprID: Int
        public let module: TLAModule
        public let sorts: [String: SymbolicSort]
        public let config: SymbolicConfig
        public let currentStep: Int
        public let nextStep: Int

        public init(
            exprID: Int,
            module: TLAModule,
            sorts: [String: SymbolicSort],
            config: SymbolicConfig,
            currentStep: Int,
            nextStep: Int
        ) {
            self.exprID = exprID
            self.module = module
            self.sorts = sorts
            self.config = config
            self.currentStep = currentStep
            self.nextStep = nextStep
        }
    }

    struct EncodedValue {
        let termID: Int
        let sort: SymbolicSort
        let overflow: Int?
    }

    enum Frame {
        case eval(exprID: Int, env: [String: EncodedValue], depth: Int)
        case finishUnary(TLAExpr.UnaryOp)
        case finishBinary(TLAExpr.BinaryOp)
        case finishIfThenElse
        case finishCase(armCount: Int, hasOther: Bool)
        case finishLet(name: String, body: Int, env: [String: EncodedValue], depth: Int)
        case finishCall(def: TLAModule.Definition, env: [String: EncodedValue], depth: Int)
        case finishMemSet(count: Int)
        case finishMemRange
        case finishQuant(isForall: Bool, count: Int)
    }

    struct EncodeContext {
        let request: Request
        let varSet: Set<String>
        var frames: [Frame]
        var stack: [EncodedValue] = []
    }

    public struct EncodeResult: Sendable {
        public let formula: Int
        /// Overflow/range-violation guards (`true` iff an evaluated arithmetic operation exceeds
        /// the signed `bitWidth` mathematical range). Any satisfiable overflow guard refutes
        /// mathematical-integer validity (F15).
        public let overflowChecks: [Int]
    }

    public static func encode(
        _ request: Request,
        builder: inout SymbolicTermBuilder,
        budget: inout Budget
    ) throws(SymbolicError) -> Int {
        try encodeChecked(request, builder: &builder, budget: &budget).formula
    }

    public static func encodeChecked(
        _ request: Request,
        builder: inout SymbolicTermBuilder,
        budget: inout Budget
    ) throws(SymbolicError) -> EncodeResult {
        var ctx = EncodeContext(
            request: request,
            varSet: Set(request.module.variables),
            frames: [.eval(exprID: request.exprID, env: [:], depth: 0)]
        )

        while let frame = ctx.frames.popLast() {
            do { try budget.consumeSteps(operation: "symbolic.encode") } catch { throw .limitExceeded(error) }
            try processFrame(frame, ctx: &ctx, builder: &builder)
        }

        guard let top = ctx.stack.last, top.sort == .bool else {
            throw .typeMismatch("encoded TLA+ formula does not have Bool sort")
        }
        return EncodeResult(formula: top.termID, overflowChecks: top.overflow.map { [$0] } ?? [])
    }

    static func combineOverflow(_ a: Int?, _ b: Int?, builder: inout SymbolicTermBuilder) -> Int? {
        switch (a, b) {
            case (nil, nil): nil
            case (let x?, nil), (nil, let x?): x
            case (let x?, let y?): builder.or([x, y])
        }
    }

    static func guardOverflow(_ cond: Int, _ ov: Int?, builder: inout SymbolicTermBuilder) -> Int? {
        ov.map { builder.and([cond, $0]) }
    }

    private static func processFrame(
        _ frame: Frame,
        ctx: inout EncodeContext,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) {
        switch frame {
            case .eval(let id, let env, let depth):
                guard depth <= 64 else { throw .unsupportedExpression("operator expansion depth exceeded 64") }
                guard id >= 0, id < ctx.request.module.exprs.count else {
                    throw .unsupportedExpression("invalid expression index \(id)")
                }
                try stepEval(
                    expr: ctx.request.module.exprs[id],
                    env: env,
                    depth: depth,
                    ctx: &ctx,
                    builder: &builder
                )
            case .finishUnary(let op):
                let arg = ctx.stack.removeLast()
                ctx.stack.append(try encodeUnary(op: op, arg: arg, builder: &builder))
            case .finishBinary(let op):
                let rhs = ctx.stack.removeLast()
                let lhs = ctx.stack.removeLast()
                ctx.stack.append(try encodeBinary(op: op, lhs: lhs, rhs: rhs, builder: &builder))
            case .finishIfThenElse:
                try finishIfThenElse(ctx: &ctx, builder: &builder)
            case .finishCase(let armCount, let hasOther):
                ctx.stack.append(
                    try finishCaseExpr(armCount: armCount, hasOther: hasOther, stack: &ctx.stack, builder: &builder)
                )
            case .finishLet(let name, let body, var env, let depth):
                env[name] = ctx.stack.removeLast()
                ctx.frames.append(.eval(exprID: body, env: env, depth: depth + 1))
            case .finishCall(let def, var env, let depth):
                let start = ctx.stack.count - def.parameters.count
                for i in 0 ..< def.parameters.count { env[def.parameters[i]] = ctx.stack[start + i] }
                ctx.stack.removeLast(def.parameters.count)
                ctx.frames.append(.eval(exprID: def.body, env: env, depth: depth + 1))
            case .finishMemSet(let count):
                try finishMemSet(count: count, ctx: &ctx, builder: &builder)
            case .finishMemRange:
                try finishMemRange(ctx: &ctx, builder: &builder)
            case .finishQuant(let isForall, let count):
                let start = ctx.stack.count - count
                let items = Array(ctx.stack[start...])
                ctx.stack.removeLast(count)
                let ovs = items.compactMap(\.overflow)
                let ov = ovs.isEmpty ? nil : builder.or(ovs)
                ctx.stack.append(
                    EncodedValue(
                        termID: isForall ? builder.and(items.map(\.termID)) : builder.or(items.map(\.termID)),
                        sort: .bool,
                        overflow: ov
                    )
                )
        }
    }

    private static func finishIfThenElse(
        ctx: inout EncodeContext,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) {
        let elseVal = ctx.stack.removeLast()
        let thenVal = ctx.stack.removeLast()
        let condVal = ctx.stack.removeLast()
        guard condVal.sort == .bool else { throw .typeMismatch("IF condition must be Bool") }
        guard thenVal.sort == elseVal.sort else { throw .typeMismatch("IF branches must share a sort") }
        let thenOv = guardOverflow(condVal.termID, thenVal.overflow, builder: &builder)
        let elseOv = guardOverflow(builder.not(condVal.termID), elseVal.overflow, builder: &builder)
        let ov = combineOverflow(
            condVal.overflow,
            combineOverflow(thenOv, elseOv, builder: &builder),
            builder: &builder
        )
        ctx.stack.append(
            EncodedValue(
                termID: builder.ite(condVal.termID, thenVal.termID, elseVal.termID),
                sort: thenVal.sort,
                overflow: ov
            )
        )
    }

    private static func finishMemSet(
        count: Int,
        ctx: inout EncodeContext,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) {
        let start = ctx.stack.count - count
        let elems = Array(ctx.stack[start...])
        ctx.stack.removeLast(count)
        let target = ctx.stack.removeLast()
        var disj: [Int] = []
        disj.reserveCapacity(elems.count)
        var ov = target.overflow
        for e in elems {
            guard e.sort == target.sort else { throw .typeMismatch("set membership element sort mismatch") }
            disj.append(builder.eq(target.termID, e.termID))
            ov = combineOverflow(ov, e.overflow, builder: &builder)
        }
        ctx.stack.append(EncodedValue(termID: builder.or(disj), sort: .bool, overflow: ov))
    }

    private static func finishMemRange(
        ctx: inout EncodeContext,
        builder: inout SymbolicTermBuilder
    ) throws(SymbolicError) {
        let hi = ctx.stack.removeLast()
        let lo = ctx.stack.removeLast()
        let target = ctx.stack.removeLast()
        guard case .signedBV = target.sort, lo.sort == target.sort, hi.sort == target.sort else {
            throw .typeMismatch("range membership requires integer sort")
        }
        let ge = builder.apply("bvsge", [target.termID, lo.termID])
        let le = builder.apply("bvsle", [target.termID, hi.termID])
        let ov = combineOverflow(
            target.overflow,
            combineOverflow(lo.overflow, hi.overflow, builder: &builder),
            builder: &builder
        )
        ctx.stack.append(EncodedValue(termID: builder.and([ge, le]), sort: .bool, overflow: ov))
    }
}
