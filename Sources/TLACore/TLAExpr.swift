/// Arena-indexed TLA+ core expression AST (non-recursive, ADR-0003).
public enum TLAExpr: Hashable, Sendable {
    public struct FieldEntry: Hashable, Sendable {
        public let key: String
        public let expr: Int

        public init(key: String, expr: Int) {
            self.key = key
            self.expr = expr
        }
    }

    public struct CaseArm: Hashable, Sendable {
        /// `nil` represents the `OTHER` default arm.
        public let condition: Int?
        public let body: Int

        public init(condition: Int?, body: Int) {
            self.condition = condition
            self.body = body
        }
    }

    public enum UnaryOp: Hashable, Sendable {
        case not
        case negate
        case cardinality
        case domain
        case bigUnion
        case subset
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
        case concat
    }

    case bool(Bool)
    case int(Int)
    case string(String)
    case ident(String)
    case primed(String)
    case unary(UnaryOp, Int)
    case binary(BinaryOp, Int, Int)
    case ifThenElse(cond: Int, thenBranch: Int, elseBranch: Int)
    case letIn(name: String, value: Int, body: Int)
    case caseExpr([CaseArm])
    /// Temporal box-action formula `[][action]_vars`.
    case boxAction(action: Int, vars: String)
    case setLiteral([Int])
    case setFilter(variable: String, domain: Int, predicate: Int)
    case tupleLiteral([Int])
    case recordLiteral([FieldEntry])
    case funcLiteral(variable: String, domain: Int, body: Int)
    case funcSet(domain: Int, codomain: Int)
    case funcApply(funcExpr: Int, arg: Int)
    case funcExcept(base: Int, key: Int, value: Int)
    case fieldAccess(Int, String)
    case unchanged([String])
    case call(String, [Int])
    case exists(variable: String, domain: Int, body: Int)
    case forall(variable: String, domain: Int, body: Int)
    case choose(variable: String, domain: Int, body: Int)
}
