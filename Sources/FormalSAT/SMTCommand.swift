/// Top-level SMT-LIB2 command.
public enum SMTCommand: Equatable, Sendable {
    public struct Param: Equatable, Sendable {
        public let name: String
        public let sort: SMTSort

        public init(name: String, sort: SMTSort) {
            self.name = name
            self.sort = sort
        }
    }

    case setLogic(String)
    case declareConst(name: String, sort: SMTSort)
    case declareFun(name: String, params: [SMTSort], result: SMTSort)
    case defineFun(name: String, params: [Param], result: SMTSort, body: Int)
    case assert(term: Int)
    case push(Int)
    case pop(Int)
    case checkSat
    case getModel
    case getValue([String])
}
