/// Arena-backed PlusCal AST (non-recursive value types per ADR-0003).
public struct PlusCalProgram: Equatable, Sendable {
    public struct VarDecl: Equatable, Sendable {
        public let name: String
        public let isSetMembership: Bool
        public let initExpr: String
    }

    public struct Assignment: Equatable, Sendable {
        public let target: String
        public let indexExpr: String?
        public let valueExpr: String
    }

    public struct ProcessDecl: Equatable, Sendable {
        public let name: String
        public let isFair: Bool
        public let isSet: Bool
        public let idExpr: String
        public let locals: [VarDecl]
        public let body: [Int]
    }

    public let name: String
    public let isFair: Bool
    public let isCSyntax: Bool
    public let globals: [VarDecl]
    public let singleBody: [Int]
    public let processes: [ProcessDecl]
    public let stmts: [PlusCalStmt]
    public let outerModuleName: String?
    public let outerPrefix: String
    public let outerSuffix: String
}

/// A single PlusCal statement stored in ``PlusCalProgram/stmts`` arena.
public enum PlusCalStmt: Equatable, Sendable {
    case label(name: String, body: [Int])
    case assign([PlusCalProgram.Assignment])
    case await(expr: String)
    case assert(expr: String)
    case skip
    case goto(label: String)
    case ifElse(condition: String, thenBody: [Int], elseBody: [Int])
    case whileLoop(condition: String, body: [Int])
    case either(branches: [[Int]])
    case with(variable: String, isSet: Bool, domainExpr: String, body: [Int])
}
