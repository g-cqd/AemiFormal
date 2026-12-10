public import FormalSupport

/// Typed errors raised while parsing, checking, or auditing a Lean 4 kernel environment.
public enum LeanError: Error, Hashable, Sendable, CustomStringConvertible {
    case limit(LimitError)
    case parseError(line: Int, message: String)
    case invalidIndex(kind: String, index: Int)
    case duplicateDeclaration(String)
    case unknownConstant(String)
    case unknownBoundVariable(Int)
    case universeCountMismatch(name: String, expected: Int, actual: Int)
    case expectedSort(String)
    case expectedFunction(String)
    case typeMismatch(declaration: String, detail: String)
    case disallowedAxiom(declaration: String, axiom: String)

    public var description: String {
        switch self {
            case .limit(let error): error.description
            case .parseError(let line, let message): "line \(line): \(message)"
            case .invalidIndex(let kind, let index): "invalid \(kind) index \(index)"
            case .duplicateDeclaration(let name): "duplicate declaration `\(name)`"
            case .unknownConstant(let name): "unknown constant `\(name)`"
            case .unknownBoundVariable(let index): "unbound de Bruijn variable #\(index)"
            case .universeCountMismatch(let name, let expected, let actual):
                "constant `\(name)` expects \(expected) universe parameter(s), got \(actual)"
            case .expectedSort(let detail): "expected Sort, got \(detail)"
            case .expectedFunction(let detail): "expected function type, got \(detail)"
            case .typeMismatch(let declaration, let detail): "type mismatch in `\(declaration)`: \(detail)"
            case .disallowedAxiom(let declaration, let axiom):
                "`\(declaration)` depends on disallowed axiom `\(axiom)`"
        }
    }
}
