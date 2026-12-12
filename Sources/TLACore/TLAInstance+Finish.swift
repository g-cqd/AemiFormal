internal import FormalSupport

extension TLAInstance {
    static func finishClone(_ frame: CloneFrame, results: inout [Int]) throws(TLAError) -> TLAExpr {
        switch frame {
            case .visit: throw .evalError("unexpected visit frame")
            case .buildUnary(let op): return .unary(op, try pop(&results))
            case .buildBinary(let op):
                let r = try pop(&results)
                return .binary(op, try pop(&results), r)
            case .buildIf:
                let e = try pop(&results)
                let t = try pop(&results)
                return .ifThenElse(cond: try pop(&results), thenBranch: t, elseBranch: e)
            case .buildLet(let n):
                let b = try pop(&results)
                return .letIn(name: n, value: try pop(&results), body: b)
            case .buildCase(let hasConds):
                var arms: [TLAExpr.CaseArm] = []
                for hasCond in hasConds.reversed() {
                    let body = try pop(&results)
                    let cond = hasCond ? try pop(&results) : nil
                    arms.append(.init(condition: cond, body: body))
                }
                return .caseExpr(Array(arms.reversed()))
            case .buildBoxAction(let v): return .boxAction(action: try pop(&results), vars: v)
            case .buildSetLiteral(let n): return .setLiteral(try popN(n, &results))
            case .buildSetFilter(let v):
                let p = try pop(&results)
                return .setFilter(variable: v, domain: try pop(&results), predicate: p)
            case .buildTuple(let n): return .tupleLiteral(try popN(n, &results))
            case .buildRecord(let keys):
                let vals = try popN(keys.count, &results)
                return .recordLiteral(zip(keys, vals).map { .init(key: $0, expr: $1) })
            case .buildFuncLiteral(let v):
                let b = try pop(&results)
                return .funcLiteral(variable: v, domain: try pop(&results), body: b)
            case .buildFuncSet:
                let c = try pop(&results)
                return .funcSet(domain: try pop(&results), codomain: c)
            case .buildFuncApply:
                let arg = try pop(&results)
                return .funcApply(funcExpr: try pop(&results), arg: arg)
            case .buildFuncExcept:
                let val = try pop(&results)
                let key = try pop(&results)
                return .funcExcept(base: try pop(&results), key: key, value: val)
            case .buildFieldAccess(let f): return .fieldAccess(try pop(&results), f)
            case .buildCall(let n, let c): return .call(n, try popN(c, &results))
            case .buildQuantifier(let kind, let v):
                let b = try pop(&results)
                let d = try pop(&results)
                if kind == 1 { return .forall(variable: v, domain: d, body: b) }
                if kind == 2 { return .choose(variable: v, domain: d, body: b) }
                return .exists(variable: v, domain: d, body: b)
        }
    }

    private static func pop(_ stack: inout [Int]) throws(TLAError) -> Int {
        guard let v = stack.popLast() else { throw .evalError("TLAInstance stack underflow") }
        return v
    }

    private static func popN(_ count: Int, _ stack: inout [Int]) throws(TLAError) -> [Int] {
        guard count <= stack.count else { throw .evalError("TLAInstance stack underflow") }
        let out = Array(stack[(stack.count - count)...])
        stack.removeLast(count)
        return out
    }
}
