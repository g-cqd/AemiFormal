internal import FormalSupport

extension LeanOLeanReader {
    struct DecodeState {
        var env: LeanEnvironment
        var levelMemo: [Int: Int] = [:]
        var exprMemo: [Int: Int] = [:]
        /// `InductiveVal.all` per inductive (mutual block members), keyed byte-exactly.
        var inductiveAll: [LeanExactName: [String]] = [:]
    }

    private enum ExprFrame {
        case visit(Value)
        case finishApp(offset: Int)
        case finishBinder(offset: Int, isLam: Bool, name: String, info: LeanExpr.BinderInfo)
        case finishLet(offset: Int, name: String)
        case finishMData(offset: Int)
        case finishProj(offset: Int, typeName: String, fieldIndex: Int)
    }

    /// Iteratively decodes a `Lean.Expr` DAG into `state.env`, memoizing object offsets in `state.exprMemo`.
    func decodeExpr(
        _ value: Value,
        state: inout DecodeState,
        budget: inout Budget
    ) throws(LeanError) -> Int {
        var stack: [ExprFrame] = [.visit(value)]
        var results: [Int] = []

        while let frame = stack.popLast() {
            do {
                try budget.consumeSteps(operation: "LeanOLeanReader.decodeExpr")
                try budget.checkDepth(stack.count, operation: "LeanOLeanReader.decodeExpr")
            } catch { throw .limit(error) }

            switch frame {
                case .visit(.scalar(let s)):
                    throw .parseError(line: 0, message: "unexpected scalar \(s) in Lean.Expr")
                case .visit(.object(let off)):
                    if let cached = state.exprMemo[off] {
                        results.append(cached)
                        continue
                    }
                    try stepDecodeExprCtor(at: off, state: &state, stack: &stack, results: &results, budget: &budget)
                case .finishApp(let off):
                    guard let arg = results.popLast(), let fn = results.popLast() else {
                        throw .invalidIndex(kind: "olean-expr", index: off)
                    }
                    let id = try state.env.internExpr(.app(fn: fn, arg: arg), budget: &budget)
                    state.exprMemo[off] = id
                    results.append(id)
                case .finishBinder(let off, let isLam, let name, let info):
                    guard let body = results.popLast(), let domain = results.popLast() else {
                        throw .invalidIndex(kind: "olean-expr", index: off)
                    }
                    let expr: LeanExpr =
                        isLam
                        ? .lam(name: name, domain: domain, body: body, info: info)
                        : .forallE(name: name, domain: domain, body: body, info: info)
                    let id = try state.env.internExpr(expr, budget: &budget)
                    state.exprMemo[off] = id
                    results.append(id)
                case .finishLet(let off, let name):
                    guard let body = results.popLast(), let val = results.popLast(), let ty = results.popLast() else {
                        throw .invalidIndex(kind: "olean-expr", index: off)
                    }
                    let id = try state.env.internExpr(
                        .letE(name: name, type: ty, value: val, body: body),
                        budget: &budget
                    )
                    state.exprMemo[off] = id
                    results.append(id)
                case .finishMData(let off):
                    guard let inner = results.last else { throw .invalidIndex(kind: "olean-expr", index: off) }
                    state.exprMemo[off] = inner
                case .finishProj(let off, let typeName, let fieldIndex):
                    guard let structExpr = results.popLast() else {
                        throw .invalidIndex(kind: "olean-expr", index: off)
                    }
                    let id = try state.env.internExpr(
                        .proj(typeName: typeName, index: fieldIndex, structExpr: structExpr),
                        budget: &budget
                    )
                    state.exprMemo[off] = id
                    results.append(id)
            }
        }
        guard let finalID = results.last else { throw .invalidIndex(kind: "olean-expr", index: 0) }
        return finalID
    }

    private func stepDecodeExprCtor(
        at off: Int,
        state: inout DecodeState,
        stack: inout [ExprFrame],
        results: inout [Int],
        budget: inout Budget
    ) throws(LeanError) {
        let ctor = try readCtor(at: off, budget: &budget)
        switch ctor.tag {
            case 0 where ctor.fields.count >= 1:  // bvar
                let nat = try readNat(ctor.fields[0], budget: &budget)
                guard let u64 = nat.uint64Value, let idx = Int(exactly: u64) else {
                    throw .parseError(line: 0, message: "bvar index overflow at \(off)")
                }
                let id = try state.env.internExpr(.bvar(idx), budget: &budget)
                state.exprMemo[off] = id
                results.append(id)
            case 3 where ctor.fields.count >= 1:  // sort
                let lvl = try decodeLevel(
                    ctor.fields[0],
                    into: &state.env,
                    levelMemo: &state.levelMemo,
                    budget: &budget
                )
                let id = try state.env.internExpr(.sort(level: lvl), budget: &budget)
                state.exprMemo[off] = id
                results.append(id)
            case 4 where ctor.fields.count >= 2:  // const
                let name = try readName(ctor.fields[0], budget: &budget)
                let lvlVals = try readList(ctor.fields[1], budget: &budget)
                var lvls: [Int] = []
                lvls.reserveCapacity(lvlVals.count)
                for lv in lvlVals {
                    lvls.append(try decodeLevel(lv, into: &state.env, levelMemo: &state.levelMemo, budget: &budget))
                }
                let id = try state.env.internExpr(.const(name: name, levels: lvls), budget: &budget)
                state.exprMemo[off] = id
                results.append(id)
            case 5 where ctor.fields.count >= 2:  // app
                stack.append(.finishApp(offset: off))
                stack.append(.visit(ctor.fields[1]))
                stack.append(.visit(ctor.fields[0]))
            case 6,
                7 where ctor.fields.count >= 3:  // lam, forallE
                let name = try readName(ctor.fields[0], budget: &budget)
                let rawBI: UInt8 = ctor.scalarBytes.count > 8 ? ctor.scalarBytes[8] : 0
                let info = Self.decodeBinderInfo(rawBI)
                stack.append(.finishBinder(offset: off, isLam: ctor.tag == 6, name: name, info: info))
                stack.append(.visit(ctor.fields[2]))
                stack.append(.visit(ctor.fields[1]))
            case 8 where ctor.fields.count >= 4:  // letE
                let name = try readName(ctor.fields[0], budget: &budget)
                stack.append(.finishLet(offset: off, name: name))
                stack.append(.visit(ctor.fields[3]))
                stack.append(.visit(ctor.fields[2]))
                stack.append(.visit(ctor.fields[1]))
            case 9 where ctor.fields.count >= 1:  // lit
                let id = try decodeLiteral(ctor.fields[0], into: &state.env, budget: &budget)
                state.exprMemo[off] = id
                results.append(id)
            case 10 where ctor.fields.count >= 2:  // mdata
                stack.append(.finishMData(offset: off))
                stack.append(.visit(ctor.fields[1]))
            case 11 where ctor.fields.count >= 3:  // proj
                let typeName = try readName(ctor.fields[0], budget: &budget)
                let idxNat = try readNat(ctor.fields[1], budget: &budget)
                guard let u64 = idxNat.uint64Value, let fieldIdx = Int(exactly: u64) else {
                    throw .parseError(line: 0, message: "proj field index overflow at \(off)")
                }
                stack.append(.finishProj(offset: off, typeName: typeName, fieldIndex: fieldIdx))
                stack.append(.visit(ctor.fields[2]))
            default:
                throw .parseError(line: 0, message: "unsupported Lean.Expr tag \(ctor.tag) at \(off)")
        }
    }

    private func decodeLiteral(
        _ value: Value,
        into env: inout LeanEnvironment,
        budget: inout Budget
    ) throws(LeanError) -> Int {
        guard case .object(let off) = value else {
            throw .parseError(line: 0, message: "unexpected scalar in Lean.Literal")
        }
        let ctor = try readCtor(at: off, budget: &budget)
        guard ctor.fields.count >= 1 else {
            throw .parseError(line: 0, message: "malformed Lean.Literal at \(off)")
        }
        if ctor.tag == 0 {
            let nat = try readNat(ctor.fields[0], budget: &budget)
            return try env.internExpr(.litNat(nat), budget: &budget)
        }
        if ctor.tag == 1, case .object(let strOff) = ctor.fields[0] {
            let str = try readString(at: strOff, budget: &budget)
            return try env.internExpr(.litStr(str), budget: &budget)
        }
        throw .parseError(line: 0, message: "unsupported Lean.Literal tag \(ctor.tag) at \(off)")
    }

    private static func decodeBinderInfo(_ raw: UInt8) -> LeanExpr.BinderInfo {
        switch raw {
            case 1: .implicit
            case 2: .strictImplicit
            case 3: .instImplicit
            default: .default
        }
    }
}
