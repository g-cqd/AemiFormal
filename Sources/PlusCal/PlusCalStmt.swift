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
