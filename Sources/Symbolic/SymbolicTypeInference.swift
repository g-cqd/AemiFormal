public import FormalSupport
public import TLACore

/// Infers `Bool` vs signed bit-vector sorts for TLA+ state variables by scanning definitions
/// iteratively without recursion (ADR-0003).
public enum SymbolicTypeInference {
    private struct InferContext {
        let module: TLAModule
        let varSet: Set<String>
        let config: SymbolicConfig
        var inferred: [String: SymbolicSort]
    }

    public static func inferSorts(
        module: TLAModule,
        config: SymbolicConfig,
        budget: inout Budget
    ) throws(SymbolicError) -> [String: SymbolicSort] {
        var ctx = InferContext(
            module: module,
            varSet: Set(module.variables),
            config: config,
            inferred: config.variableSorts
        )
        let roots: [Int] = [
            module.definitions[config.initName]?.body,
            config.typeInvariantName.flatMap { module.definitions[$0]?.body },
            module.definitions["TypeOK"]?.body,
            module.definitions[config.nextName]?.body,
            module.definitions[config.invariantName]?.body
        ]
        .compactMap { $0 }

        var worklist = roots
        var seen: Set<Int> = []
        while let exprID = worklist.popLast() {
            do { try budget.consumeSteps(operation: "symbolic.inferSorts") } catch { throw .limitExceeded(error) }
            guard seen.insert(exprID).inserted, exprID >= 0, exprID < module.exprs.count else { continue }
            visitExpr(module.exprs[exprID], ctx: &ctx, worklist: &worklist)
        }

        for v in module.variables where ctx.inferred[v] == nil {
            ctx.inferred[v] = .signedBV(config.bitWidth)
        }
        return ctx.inferred
    }

    private static func visitExpr(_ expr: TLAExpr, ctx: inout InferContext, worklist: inout [Int]) {
        switch expr {
            case .unary(let op, let child):
                if op == .not { markIfVar(child, as: .bool, ctx: &ctx) }
                if op == .negate { markIfVar(child, as: .signedBV(ctx.config.bitWidth), ctx: &ctx) }
                worklist.append(child)
            case .binary(let op, let lhs, let rhs):
                inferBinary(op: op, lhs: lhs, rhs: rhs, ctx: &ctx)
                worklist.append(contentsOf: [lhs, rhs])
            case .ifThenElse(let cond, let thenB, let elseB):
                markIfVar(cond, as: .bool, ctx: &ctx)
                worklist.append(contentsOf: [cond, thenB, elseB])
            case .letIn(_, let val, let body):
                worklist.append(contentsOf: [val, body])
            case .caseExpr(let arms):
                for arm in arms {
                    if let c = arm.condition { worklist.append(c) }
                    worklist.append(arm.body)
                }
            case .call(let name, let args):
                if let def = ctx.module.definitions[name] { worklist.append(def.body) }
                worklist.append(contentsOf: args)
            case .setLiteral(let elems):
                worklist.append(contentsOf: elems)
            case .exists(_, let dom, let body), .forall(_, let dom, let body), .choose(_, let dom, let body):
                worklist.append(contentsOf: [dom, body])
            default:
                break
        }
    }

    private static func inferBinary(
        op: TLAExpr.BinaryOp,
        lhs: Int,
        rhs: Int,
        ctx: inout InferContext
    ) {
        let bv = SymbolicSort.signedBV(ctx.config.bitWidth)
        switch op {
            case .and, .or, .implies, .iff:
                markIfVar(lhs, as: .bool, ctx: &ctx)
                markIfVar(rhs, as: .bool, ctx: &ctx)
            case .lt, .le, .gt, .ge, .add, .sub, .mul, .div, .mod, .range:
                markIfVar(lhs, as: bv, ctx: &ctx)
                markIfVar(rhs, as: bv, ctx: &ctx)
            case .eq, .neq:
                if isBoolLiteral(rhs, module: ctx.module) {
                    markIfVar(lhs, as: .bool, ctx: &ctx)
                } else if isBoolLiteral(lhs, module: ctx.module) {
                    markIfVar(rhs, as: .bool, ctx: &ctx)
                } else if isIntLiteral(rhs, module: ctx.module) {
                    markIfVar(lhs, as: bv, ctx: &ctx)
                } else if isIntLiteral(lhs, module: ctx.module) {
                    markIfVar(rhs, as: bv, ctx: &ctx)
                }
            case .mem, .notMem:
                if case .ident("BOOLEAN") = ctx.module.exprs[rhs] {
                    markIfVar(lhs, as: .bool, ctx: &ctx)
                } else if case .binary(.range, _, _) = ctx.module.exprs[rhs] {
                    markIfVar(lhs, as: bv, ctx: &ctx)
                }
            default:
                break
        }
    }

    private static func markIfVar(_ exprID: Int, as sort: SymbolicSort, ctx: inout InferContext) {
        guard exprID >= 0, exprID < ctx.module.exprs.count else { return }
        switch ctx.module.exprs[exprID] {
            case .ident(let n) where ctx.varSet.contains(n), .primed(let n) where ctx.varSet.contains(n):
                if ctx.inferred[n] == nil { ctx.inferred[n] = sort }
            default:
                break
        }
    }

    private static func isBoolLiteral(_ id: Int, module: TLAModule) -> Bool {
        guard id >= 0, id < module.exprs.count else { return false }
        if case .bool = module.exprs[id] { return true }
        return false
    }

    private static func isIntLiteral(_ id: Int, module: TLAModule) -> Bool {
        guard id >= 0, id < module.exprs.count else { return false }
        if case .int = module.exprs[id] { return true }
        return false
    }
}
