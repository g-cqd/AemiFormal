/// A top-level declaration in a Lean 4 kernel environment.
public enum LeanDeclaration: Hashable, Sendable {
    case axiom(name: String, levelParams: [String], type: Int)
    case definition(name: String, levelParams: [String], type: Int, value: Int)
    case theorem(name: String, levelParams: [String], type: Int, value: Int)
    case quotient(name: String, levelParams: [String], type: Int)

    public var name: String {
        switch self {
            case .axiom(let name, _, _): name
            case .definition(let name, _, _, _): name
            case .theorem(let name, _, _, _): name
            case .quotient(let name, _, _): name
        }
    }

    public var levelParams: [String] {
        switch self {
            case .axiom(_, let params, _): params
            case .definition(_, let params, _, _): params
            case .theorem(_, let params, _, _): params
            case .quotient(_, let params, _): params
        }
    }

    public var type: Int {
        switch self {
            case .axiom(_, _, let type): type
            case .definition(_, _, let type, _): type
            case .theorem(_, _, let type, _): type
            case .quotient(_, _, let type): type
        }
    }

    public var value: Int? {
        switch self {
            case .definition(_, _, _, let value): value
            case .theorem(_, _, _, let value): value
            case .axiom: nil
            case .quotient: nil
        }
    }
}
