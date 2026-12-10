/// A top-level declaration in a Lean 4 kernel environment.
public enum LeanDeclaration: Hashable, Sendable {
    public struct InductiveInfo: Hashable, Sendable {
        public let name: String
        public let levelParams: [String]
        public let type: Int
        public let numParams: Int
        public let numIndices: Int
        public let constructors: [String]

        public init(
            name: String,
            levelParams: [String],
            type: Int,
            numParams: Int,
            numIndices: Int,
            constructors: [String]
        ) {
            self.name = name
            self.levelParams = levelParams
            self.type = type
            self.numParams = numParams
            self.numIndices = numIndices
            self.constructors = constructors
        }
    }

    public struct ConstructorInfo: Hashable, Sendable {
        public let name: String
        public let inductiveName: String
        public let levelParams: [String]
        public let type: Int
        public let numParams: Int
        public let numFields: Int
        public let ctorIndex: Int

        public init(
            name: String,
            inductiveName: String,
            levelParams: [String],
            type: Int,
            numParams: Int,
            numFields: Int,
            ctorIndex: Int
        ) {
            self.name = name
            self.inductiveName = inductiveName
            self.levelParams = levelParams
            self.type = type
            self.numParams = numParams
            self.numFields = numFields
            self.ctorIndex = ctorIndex
        }
    }

    public struct RecursorInfo: Hashable, Sendable {
        public let name: String
        public let inductiveName: String
        public let levelParams: [String]
        public let type: Int
        public let numParams: Int
        public let numMotives: Int
        public let numMinors: Int
        public let numIndices: Int
        public let isK: Bool
        public let rules: [String: Int]

        public init(
            name: String,
            inductiveName: String,
            levelParams: [String],
            type: Int,
            numParams: Int,
            numMotives: Int,
            numMinors: Int,
            numIndices: Int,
            isK: Bool = false,
            rules: [String: Int]
        ) {
            self.name = name
            self.inductiveName = inductiveName
            self.levelParams = levelParams
            self.type = type
            self.numParams = numParams
            self.numMotives = numMotives
            self.numMinors = numMinors
            self.numIndices = numIndices
            self.isK = isK
            self.rules = rules
        }
    }

    case axiom(name: String, levelParams: [String], type: Int)
    case definition(name: String, levelParams: [String], type: Int, value: Int)
    case opaque(name: String, levelParams: [String], type: Int, value: Int)
    case theorem(name: String, levelParams: [String], type: Int, value: Int)
    case inductive(InductiveInfo)
    case constructor(ConstructorInfo)
    case recursor(RecursorInfo)
    case quotient(name: String, levelParams: [String], type: Int)

    public var name: String {
        switch self {
            case .axiom(let n, _, _), .definition(let n, _, _, _), .opaque(let n, _, _, _),
                .theorem(let n, _, _, _), .quotient(let n, _, _):
                n
            case .inductive(let info): info.name
            case .constructor(let info): info.name
            case .recursor(let info): info.name
        }
    }

    public var levelParams: [String] {
        switch self {
            case .axiom(_, let p, _), .definition(_, let p, _, _), .opaque(_, let p, _, _),
                .theorem(_, let p, _, _), .quotient(_, let p, _):
                p
            case .inductive(let info): info.levelParams
            case .constructor(let info): info.levelParams
            case .recursor(let info): info.levelParams
        }
    }

    public var type: Int {
        switch self {
            case .axiom(_, _, let t), .definition(_, _, let t, _), .opaque(_, _, let t, _),
                .theorem(_, _, let t, _), .quotient(_, _, let t):
                t
            case .inductive(let info): info.type
            case .constructor(let info): info.type
            case .recursor(let info): info.type
        }
    }

    public var value: Int? {
        switch self {
            case .definition(_, _, _, let v), .opaque(_, _, _, let v), .theorem(_, _, _, let v): v
            default: nil
        }
    }
}
