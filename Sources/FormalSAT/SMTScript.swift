/// Parsed SMT-LIB2 script with a hash-consed term arena.
public struct SMTScript: Sendable {
    public var commands: [SMTCommand]
    public var terms: [SMTTerm]

    public init(commands: [SMTCommand] = [], terms: [SMTTerm] = []) {
        self.commands = commands
        self.terms = terms
    }
}
