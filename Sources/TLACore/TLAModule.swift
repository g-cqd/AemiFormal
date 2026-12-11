/// A parsed TLA+ module containing its declared variables, constants, arena of expressions,
/// and operator definitions.
public struct TLAModule: Hashable, Sendable {
    public struct Definition: Hashable, Sendable {
        public let name: String
        public let parameters: [String]
        public let body: Int

        public init(name: String, parameters: [String], body: Int) {
            self.name = name
            self.parameters = parameters
            self.body = body
        }
    }

    public let name: String
    public let variables: [String]
    public let constants: [String]
    public var definitions: [String: Definition]
    public var exprs: [TLAExpr]

    public init(
        name: String,
        variables: [String],
        constants: [String],
        definitions: [String: Definition],
        exprs: [TLAExpr]
    ) {
        self.name = name
        self.variables = variables
        self.constants = constants
        self.definitions = definitions
        self.exprs = exprs
    }
}
