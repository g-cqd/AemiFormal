/// A top-level declaration in a Lean 4 environment.
///
/// Rare heavy payloads (`InductiveInfo`, `ConstructorInfo`, `RecursorInfo`) are immutable `final class`
/// boxes so `MemoryLayout<LeanDeclaration>.stride` stays compact (48 B instead of 96 B) for the
/// dominant `.definition`, `.theorem`, and `.axiom` cases.
public enum LeanDeclaration: Equatable, Sendable {
    public final class InductiveInfo: Equatable, Sendable {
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

        public static func == (lhs: InductiveInfo, rhs: InductiveInfo) -> Bool {
            lhs === rhs
                || (leanExactStringEquals(lhs.name, rhs.name) && leanExactStringsEqual(lhs.levelParams, rhs.levelParams)
                    && lhs.type == rhs.type
                    && lhs.numParams == rhs.numParams && lhs.numIndices == rhs.numIndices
                    && leanExactStringsEqual(lhs.constructors, rhs.constructors))
        }
    }

    public final class ConstructorInfo: Equatable, Sendable {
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

        public static func == (lhs: ConstructorInfo, rhs: ConstructorInfo) -> Bool {
            lhs === rhs
                || (leanExactStringEquals(lhs.name, rhs.name)
                    && leanExactStringEquals(lhs.inductiveName, rhs.inductiveName)
                    && leanExactStringsEqual(lhs.levelParams, rhs.levelParams) && lhs.type == rhs.type
                    && lhs.numParams == rhs.numParams && lhs.numFields == rhs.numFields
                    && lhs.ctorIndex == rhs.ctorIndex)
        }
    }

    public final class RecursorInfo: Equatable, Sendable {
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
        /// Byte-exact (UTF-8) rule table: NFC/NFD constructor names stay distinct (Report #24).
        let exactRules: [LeanExactName: Int]

        /// Builds a recursor from an ordered rule list so NFC/NFD constructor names never collide.
        init(
            name: String,
            inductiveName: String,
            levelParams: [String],
            type: Int,
            numParams: Int,
            numMotives: Int,
            numMinors: Int,
            numIndices: Int,
            isK: Bool,
            ruleList: [(ctor: String, rhs: Int)]
        ) {
            var exact: [LeanExactName: Int] = [:]
            var plain: [String: Int] = [:]
            for (c, r) in ruleList {
                exact[LeanExactName(c)] = r
                plain[c] = r
            }
            self.name = name
            self.inductiveName = inductiveName
            self.levelParams = levelParams
            self.type = type
            self.numParams = numParams
            self.numMotives = numMotives
            self.numMinors = numMinors
            self.numIndices = numIndices
            self.isK = isK
            self.rules = plain
            self.exactRules = exact
        }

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
            var exact: [LeanExactName: Int] = [:]
            for (c, r) in rules { exact[LeanExactName(c)] = r }
            self.exactRules = exact
        }

        public static func == (lhs: RecursorInfo, rhs: RecursorInfo) -> Bool {
            lhs === rhs
                || (leanExactStringEquals(lhs.name, rhs.name)
                    && leanExactStringEquals(lhs.inductiveName, rhs.inductiveName)
                    && leanExactStringsEqual(lhs.levelParams, rhs.levelParams) && lhs.type == rhs.type
                    && lhs.numParams == rhs.numParams && lhs.numMotives == rhs.numMotives
                    && lhs.numMinors == rhs.numMinors && lhs.numIndices == rhs.numIndices
                    && lhs.isK == rhs.isK && lhs.exactRules == rhs.exactRules)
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
