/// Top-level SMT-LIB2 command.
public enum SMTCommand: Equatable, Sendable {
    case setLogic(String)
    case declareConst(name: String, sort: SMTSort)
    case assert(term: Int)
    case push(Int)
    case pop(Int)
    case checkSat
    case getModel
}
