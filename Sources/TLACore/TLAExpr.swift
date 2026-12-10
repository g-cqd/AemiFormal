/// Arena-indexed TLA+ core expression AST (non-recursive, ADR-0003).
public enum TLAExpr: Hashable, Sendable {
    public enum UnaryOp: Hashable, Sendable {
        case not
        case negate
        case cardinality
    }

    public enum BinaryOp: Hashable, Sendable {
        case and
        case or
        case implies
        case iff
        case eq
        case neq
        case lt
        case le
        case gt
        case ge
        case add
        case sub
        case mul
        case div
        case mod
        case range
        case mem
        case notMem
        case subseteq
        case union
        case intersect
        case setMinus
    }

    case bool(Bool)
    case int(Int)
    case string(String)
    case ident(String)
    case primed(String)
    case unary(UnaryOp, Int)
    case binary(BinaryOp, Int, Int)
    case ifThenElse(cond: Int, thenBranch: Int, elseBranch: Int)
    case setLiteral([Int])
    case tupleLiteral([Int])
    case recordLiteral([(String, Int)])
    case fieldAccess(Int, String)
    case unchanged([String])
    case call(String, [Int])
    case exists(variable: String, domain: Int, body: Int)
    case forall(variable: String, domain: Int, body: Int)

    public static func == (lhs: TLAExpr, rhs: TLAExpr) -> Bool {
        switch (lhs, rhs) {
            case (.bool(let a), .bool(let b)): a == b
            case (.int(let a), .int(let b)): a == b
            case (.string(let a), .string(let b)): a == b
            case (.ident(let a), .ident(let b)): a == b
            case (.primed(let a), .primed(let b)): a == b
            case (.unary(let op1, let e1), .unary(let op2, let e2)): op1 == op2 && e1 == e2
            case (.binary(let op1, let l1, let r1), .binary(let op2, let l2, let r2)):
                op1 == op2 && l1 == l2 && r1 == r2
            case (.ifThenElse(let c1, let t1, let e1), .ifThenElse(let c2, let t2, let e2)):
                c1 == c2 && t1 == t2 && e1 == e2
            case (.setLiteral(let a), .setLiteral(let b)): a == b
            case (.tupleLiteral(let a), .tupleLiteral(let b)): a == b
            case (.recordLiteral(let a), .recordLiteral(let b)):
                a.count == b.count && zip(a, b).allSatisfy { $0.0 == $1.0 && $0.1 == $1.1 }
            case (.fieldAccess(let e1, let f1), .fieldAccess(let e2, let f2)): e1 == e2 && f1 == f2
            case (.unchanged(let a), .unchanged(let b)): a == b
            case (.call(let n1, let a1), .call(let n2, let a2)): n1 == n2 && a1 == a2
            case (.exists(let v1, let d1, let b1), .exists(let v2, let d2, let b2)):
                v1 == v2 && d1 == d2 && b1 == b2
            case (.forall(let v1, let d1, let b1), .forall(let v2, let d2, let b2)):
                v1 == v2 && d1 == d2 && b1 == b2
            default: false
        }
    }

    public func hash(into hasher: inout Hasher) {
        switch self {
            case .bool(let v):
                hasher.combine(0)
                hasher.combine(v)
            case .int(let v):
                hasher.combine(1)
                hasher.combine(v)
            case .string(let v):
                hasher.combine(2)
                hasher.combine(v)
            case .ident(let v):
                hasher.combine(3)
                hasher.combine(v)
            case .primed(let v):
                hasher.combine(4)
                hasher.combine(v)
            case .unary(let op, let e):
                hasher.combine(5)
                hasher.combine(op)
                hasher.combine(e)
            case .binary(let op, let l, let r):
                hasher.combine(6)
                hasher.combine(op)
                hasher.combine(l)
                hasher.combine(r)
            case .ifThenElse(let c, let t, let e):
                hasher.combine(7)
                hasher.combine(c)
                hasher.combine(t)
                hasher.combine(e)
            case .setLiteral(let xs):
                hasher.combine(8)
                hasher.combine(xs)
            case .tupleLiteral(let xs):
                hasher.combine(9)
                hasher.combine(xs)
            case .recordLiteral(let pairs):
                hasher.combine(10)
                for (k, v) in pairs {
                    hasher.combine(k)
                    hasher.combine(v)
                }
            case .fieldAccess(let e, let f):
                hasher.combine(11)
                hasher.combine(e)
                hasher.combine(f)
            case .unchanged(let xs):
                hasher.combine(12)
                hasher.combine(xs)
            case .call(let n, let xs):
                hasher.combine(13)
                hasher.combine(n)
                hasher.combine(xs)
            case .exists(let v, let d, let b):
                hasher.combine(14)
                hasher.combine(v)
                hasher.combine(d)
                hasher.combine(b)
            case .forall(let v, let d, let b):
                hasher.combine(15)
                hasher.combine(v)
                hasher.combine(d)
                hasher.combine(b)
        }
    }
}
