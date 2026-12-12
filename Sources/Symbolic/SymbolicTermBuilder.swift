public import FormalSAT

/// Arena builder producing ``SMTTerm`` nodes and ``SMTCommand`` sequences for symbolic queries.
public struct SymbolicTermBuilder: Sendable {
    public private(set) var terms: [SMTTerm] = []
    public private(set) var commands: [SMTCommand] = [.setLogic("QF_BV")]
    private var declared: Set<String> = []

    public init() {}

    public static func stepVarName(_ name: String, step: Int) -> String {
        "\(name)@\(step)"
    }

    public mutating func declareStepVariables(
        variables: [String],
        sorts: [String: SymbolicSort],
        step: Int
    ) {
        for name in variables {
            let sym = Self.stepVarName(name, step: step)
            guard declared.insert(sym).inserted else { continue }
            let sort = sorts[name] ?? .signedBV(16)
            commands.append(.declareConst(name: sym, sort: sort.smtSort))
        }
    }

    @discardableResult
    public mutating func intern(_ term: SMTTerm) -> Int {
        let id = terms.count
        terms.append(term)
        return id
    }

    public mutating func boolLit(_ value: Bool) -> Int {
        intern(.boolLit(value))
    }

    public mutating func bvSigned(_ value: Int64, width: Int) -> Int {
        let raw = UInt64(bitPattern: value)
        var bits: [Bool] = []
        bits.reserveCapacity(width)
        for i in 0 ..< width {
            if i < 64 {
                bits.append(((raw >> UInt64(i)) & 1) == 1)
            } else {
                bits.append(value < 0)
            }
        }
        return intern(.bvLit(bits))
    }

    public mutating func symbol(_ name: String) -> Int {
        intern(.symbol(name))
    }

    public mutating func stateVar(_ name: String, step: Int) -> Int {
        symbol(Self.stepVarName(name, step: step))
    }

    public mutating func apply(_ op: String, _ args: [Int], indices: [Int] = []) -> Int {
        intern(.apply(op: op, indices: indices, args: args))
    }

    public mutating func not(_ term: Int) -> Int {
        apply("not", [term])
    }

    public mutating func and(_ args: [Int]) -> Int {
        if args.isEmpty { return boolLit(true) }
        if args.count == 1 { return args[0] }
        return apply("and", args)
    }

    public mutating func or(_ args: [Int]) -> Int {
        if args.isEmpty { return boolLit(false) }
        if args.count == 1 { return args[0] }
        return apply("or", args)
    }

    public mutating func eq(_ lhs: Int, _ rhs: Int) -> Int {
        apply("=", [lhs, rhs])
    }

    public mutating func ite(_ cond: Int, _ thenBranch: Int, _ elseBranch: Int) -> Int {
        apply("ite", [cond, thenBranch, elseBranch])
    }

    public mutating func assertTerm(_ term: Int) {
        commands.append(.assert(term: term))
    }

    public mutating func buildCheckSat() -> SMTScript {
        var cmds = commands
        cmds.append(.checkSat)
        return SMTScript(commands: cmds, terms: terms)
    }
}
