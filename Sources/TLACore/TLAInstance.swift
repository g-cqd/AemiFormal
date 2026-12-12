public import FormalSupport

/// Strictly iterative TLA+ `INSTANCE` module instantiation & parameter substitution (Roadmap 0006).
///
/// Rewrites every expression in `source`'s definitions by replacing identifier/primed references
/// according to `substitutions`, and merges the instantiated definitions into `host` under an
/// optional namespace prefix (`prefix!DefName`).
public enum TLAInstance {
    enum CloneFrame {
        case visit(Int)
        case buildUnary(TLAExpr.UnaryOp)
        case buildBinary(TLAExpr.BinaryOp)
        case buildIf
        case buildLet(String)
        case buildCase(armConditions: [Bool])
        case buildBoxAction(String)
        case buildSetLiteral(Int)
        case buildSetFilter(String)
        case buildTuple(Int)
        case buildRecord([String])
        case buildFuncLiteral(String)
        case buildFuncSet
        case buildFuncApply
        case buildFuncExcept
        case buildFieldAccess(String)
        case buildCall(String, Int)
        case buildQuantifier(Int, String)
    }

    private struct CloneContext {
        let source: TLAModule
        let substitutions: [String: String]
        let defMap: [String: String]
        var host: TLAModule
        var memo: [Int: Int] = [:]
        var stack: [CloneFrame] = []
        var results: [Int] = []
        var budget: Budget

        mutating func allocHost(_ expr: TLAExpr) throws(TLAError) -> Int {
            do { try budget.checkNodes(host.exprs.count + 1, operation: "TLAInstance.alloc") } catch {
                throw .limit(error)
            }
            let id = host.exprs.count
            host.exprs.append(expr)
            return id
        }

        mutating func cloneExpr(_ rootID: Int) throws(TLAError) -> Int {
            stack = [.visit(rootID)]
            results = []

            while let frame = stack.popLast() {
                do {
                    try budget.consumeSteps(operation: "TLAInstance.cloneExpr")
                    try budget.checkDepth(stack.count, operation: "TLAInstance.cloneExpr")
                } catch { throw .limit(error) }

                if case .visit(let id) = frame {
                    if let cached = memo[id] {
                        results.append(cached)
                        continue
                    }
                    try pushClone(id)
                } else {
                    let built = try finishClone(frame, results: &results)
                    results.append(try allocHost(built))
                }
            }
            guard let out = results.last else { throw .evalError("empty TLAInstance clone result") }
            memo[rootID] = out
            return out
        }

        private mutating func pushClone(_ id: Int) throws(TLAError) {
            guard id >= 0, id < source.exprs.count else { throw .evalError("invalid TLA expr id \(id)") }
            let expr = source.exprs[id]
            switch expr {
                case .bool, .int, .string:
                    try recordLeaf(id, expr)
                case .ident(let name):
                    try recordLeaf(id, .ident(substitutions[name] ?? defMap[name] ?? name))
                case .primed(let name):
                    try recordLeaf(id, .primed(substitutions[name] ?? name))
                case .unchanged(let vars):
                    try recordLeaf(id, .unchanged(vars.map { substitutions[$0] ?? $0 }))
                case .unary(let op, let sub):
                    stack.append(.buildUnary(op))
                    stack.append(.visit(sub))
                case .binary(let op, let l, let r):
                    stack.append(.buildBinary(op))
                    stack.append(.visit(r))
                    stack.append(.visit(l))
                case .ifThenElse(let c, let t, let e):
                    stack.append(.buildIf)
                    stack.append(.visit(e))
                    stack.append(.visit(t))
                    stack.append(.visit(c))
                case .letIn(let n, let v, let b):
                    stack.append(.buildLet(n))
                    stack.append(.visit(b))
                    stack.append(.visit(v))
                case .caseExpr(let arms):
                    stack.append(.buildCase(armConditions: arms.map { $0.condition != nil }))
                    for arm in arms.reversed() {
                        stack.append(.visit(arm.body))
                        if let cond = arm.condition { stack.append(.visit(cond)) }
                    }
                case .boxAction(let action, let vars):
                    stack.append(.buildBoxAction(substitutions[vars] ?? vars))
                    stack.append(.visit(action))
                default:
                    pushCompound(expr)
            }
        }

        private mutating func pushCompound(_ expr: TLAExpr) {
            switch expr {
                case .setLiteral(let elems):
                    stack.append(.buildSetLiteral(elems.count))
                    for e in elems.reversed() { stack.append(.visit(e)) }
                case .setFilter(let v, let d, let p):
                    stack.append(.buildSetFilter(v))
                    stack.append(.visit(p))
                    stack.append(.visit(d))
                case .tupleLiteral(let elems):
                    stack.append(.buildTuple(elems.count))
                    for e in elems.reversed() { stack.append(.visit(e)) }
                case .recordLiteral(let fields):
                    stack.append(.buildRecord(fields.map(\.key)))
                    for f in fields.reversed() { stack.append(.visit(f.expr)) }
                case .funcLiteral(let v, let d, let b):
                    stack.append(.buildFuncLiteral(v))
                    stack.append(.visit(b))
                    stack.append(.visit(d))
                case .funcSet(let d, let c):
                    stack.append(.buildFuncSet)
                    stack.append(.visit(c))
                    stack.append(.visit(d))
                case .funcApply(let fn, let arg):
                    stack.append(.buildFuncApply)
                    stack.append(.visit(arg))
                    stack.append(.visit(fn))
                case .funcExcept(let base, let key, let val):
                    stack.append(.buildFuncExcept)
                    stack.append(.visit(val))
                    stack.append(.visit(key))
                    stack.append(.visit(base))
                case .fieldAccess(let rec, let field):
                    stack.append(.buildFieldAccess(field))
                    stack.append(.visit(rec))
                case .call(let name, let args):
                    let mapped = substitutions[name] ?? defMap[name] ?? name
                    stack.append(.buildCall(mapped, args.count))
                    for a in args.reversed() { stack.append(.visit(a)) }
                case .exists(let v, let d, let b):
                    stack.append(.buildQuantifier(0, v))
                    stack.append(.visit(b))
                    stack.append(.visit(d))
                case .forall(let v, let d, let b):
                    stack.append(.buildQuantifier(1, v))
                    stack.append(.visit(b))
                    stack.append(.visit(d))
                case .choose(let v, let d, let b):
                    stack.append(.buildQuantifier(2, v))
                    stack.append(.visit(b))
                    stack.append(.visit(d))
                default:
                    break
            }
        }

        private mutating func recordLeaf(_ id: Int, _ expr: TLAExpr) throws(TLAError) {
            let out = try allocHost(expr)
            memo[id] = out
            results.append(out)
        }
    }

    /// Instantiates all definitions from `source` into `host`, applying `substitutions` (`oldName -> newName`)
    /// and optional `prefix` (`"M"` -> `"M!Op"`).
    public static func instantiate(
        module source: TLAModule,
        into host: inout TLAModule,
        prefix: String? = nil,
        substitutions: [String: String] = [:],
        budget: inout Budget
    ) throws(TLAError) {
        var defMap: [String: String] = [:]
        for defName in source.definitions.keys {
            defMap[defName] = prefix.map { "\($0)!\(defName)" } ?? defName
        }
        var ctx = CloneContext(
            source: source,
            substitutions: substitutions,
            defMap: defMap,
            host: host,
            budget: budget
        )
        for (defName, def) in source.definitions.sorted(by: { $0.key < $1.key }) {
            let newBody = try ctx.cloneExpr(def.body)
            let targetName = defMap[defName] ?? defName
            ctx.host.definitions[targetName] = TLAModule.Definition(
                name: targetName,
                parameters: def.parameters,
                body: newBody
            )
        }
        host = ctx.host
        budget = ctx.budget
    }
}
