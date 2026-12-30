internal import FormalSupport

extension TLAParser {
    enum QuantifierKind {
        case exists
        case forall
        case choose
    }

    enum ExprOp {
        case binary(TLAExpr.BinaryOp, prec: Int)
        case unary(TLAExpr.UnaryOp)
        case sentinel
    }

    enum ExprContainer {
        case root
        case paren
        case bulletList(col: Int, op: TLAExpr.BinaryOp, items: [Int])
        case ifCond(col: Int)
        case ifThen(col: Int, cond: Int)
        case ifElse(col: Int, cond: Int, thenExpr: Int)
        case letVal(col: Int, name: String)
        case letBody(col: Int, name: String, value: Int)
        case caseCond(col: Int, arms: [TLAExpr.CaseArm])
        case caseBody(col: Int, arms: [TLAExpr.CaseArm], cond: Int?)
        case set([Int])
        case setFilterDomain(variable: String)
        case setFilterPred(variable: String, domain: Int)
        case tuple([Int])
        case record(pairs: [TLAExpr.FieldEntry], currentKey: String)
        case funcDomain(variable: String)
        case funcBody(variable: String, domain: Int)
        case funcSetDomain
        case funcSetCodomain(domain: Int)
        case funcExceptKey(base: Int)
        case funcExceptVal(base: Int, key: Int)
        case funcApplyArg(base: Int)
        case boxActionBody
        case call(name: String, args: [Int])
        case quantifierDomain(col: Int, kind: QuantifierKind, variables: [String])
        case quantifierBody(col: Int, kind: QuantifierKind, variable: String, domain: Int)
        case cardinality
    }

    struct ExprState {
        var values: [Int] = []
        var ops: [ExprOp] = [.sentinel]
        var containers: [ExprContainer] = [.root]
        var expectingValue = true
    }

    /// Strictly iterative Pratt expression parser using explicit frames (zero recursion).
    mutating func parseExpression() throws(TLAError) -> Int {
        var st = ExprState()
        while true {
            do {
                try budget.consumeSteps(operation: "TLAParser.parseExpression")
                try budget.checkNodes(st.containers.count + st.ops.count, operation: "TLAParser.parseExpression")
            } catch { throw .limit(error) }

            if st.expectingValue {
                try parsePrefixToken(&st)
                continue
            }
            if try handlePostfix(&st) { continue }
            if st.containers.count == 1, isNextDefinitionStart() {
                try reduceOps(minPrec: 0, &st)
                guard let out = st.values.popLast() else {
                    throw .parseError(range: current.range, message: "empty expression")
                }
                return out
            }
            if shouldOutdentClose(st.containers.last) {
                try reduceOps(minPrec: 0, &st)
                guard let expr = st.values.popLast() else {
                    throw .parseError(range: current.range, message: "missing expression")
                }
                if let finished = try closeContainer(expr: expr, &st) { return finished }
                continue
            }
            if let (binOp, prec) = Self.binaryOperator(for: current.kind) {
                _ = advance()
                try reduceOps(minPrec: prec, &st)
                st.ops.append(.binary(binOp, prec: prec))
                st.expectingValue = true
                continue
            }
            try reduceOps(minPrec: 0, &st)
            guard let expr = st.values.popLast() else {
                throw .parseError(range: current.range, message: "missing expression value")
            }
            if let finished = try closeContainer(expr: expr, &st) { return finished }
        }
    }

    private func shouldOutdentClose(_ top: ExprContainer?) -> Bool {
        guard current.kind == .and || current.kind == .or else { return false }
        let curCol = column(of: current)
        switch top {
            case .bulletList(let col, _, _): return curCol <= col
            case .ifElse(let col, _, _): return curCol <= col
            case .letBody(let col, _, _): return curCol <= col
            case .caseBody(let col, _, _): return curCol <= col
            case .quantifierBody(let col, _, _, _): return curCol <= col
            default: return false
        }
    }

    private mutating func handlePostfix(_ st: inout ExprState) throws(TLAError) -> Bool {
        if current.kind == .dot {
            _ = advance()
            guard case .identifier(let field) = current.kind, let base = st.values.popLast() else {
                throw .parseError(range: current.range, message: "expected field name after `.`")
            }
            _ = advance()
            st.values.append(try alloc(.fieldAccess(base, field)))
            return true
        }
        if current.kind == .lBracket, let base = st.values.popLast() {
            _ = advance()
            st.ops.append(.sentinel)
            st.containers.append(.funcApplyArg(base: base))
            st.expectingValue = true
            return true
        }
        return false
    }

    private mutating func reduceOps(minPrec: Int, _ st: inout ExprState) throws(TLAError) {
        while let top = st.ops.last {
            switch top {
                case .sentinel: return
                case .unary(let u):
                    st.ops.removeLast()
                    guard let val = st.values.popLast() else {
                        throw .parseError(range: current.range, message: "missing unary operand")
                    }
                    st.values.append(try alloc(.unary(u, val)))
                case .binary(let b, let prec):
                    guard prec >= minPrec else { return }
                    st.ops.removeLast()
                    guard let rhs = st.values.popLast(), let lhs = st.values.popLast() else {
                        throw .parseError(range: current.range, message: "missing binary operand")
                    }
                    st.values.append(try alloc(.binary(b, lhs, rhs)))
            }
        }
    }

    static func binaryOperator(for kind: TLAToken.Kind) -> (TLAExpr.BinaryOp, Int)? {
        switch kind {
            case .iff: (.iff, 1)
            case .implies: (.implies, 2)
            case .or: (.or, 3)
            case .and: (.and, 4)
            case .eq: (.eq, 5)
            case .neq: (.neq, 5)
            case .lt: (.lt, 5)
            case .le: (.le, 5)
            case .gt: (.gt, 5)
            case .ge: (.ge, 5)
            case .mem: (.mem, 5)
            case .notMem: (.notMem, 5)
            case .subseteq: (.subseteq, 5)
            case .union: (.union, 6)
            case .intersect: (.intersect, 6)
            case .setMinus: (.setMinus, 6)
            case .concat: (.concat, 6)
            case .dotDot: (.range, 7)
            case .plus: (.add, 8)
            case .minus: (.sub, 8)
            case .star: (.mul, 9)
            case .div: (.div, 9)
            case .mod: (.mod, 9)
            default: nil
        }
    }
}
