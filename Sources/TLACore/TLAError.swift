public import FormalSupport

/// Typed errors raised during TLA+ lexing, parsing, configuration reading, evaluation, or model checking.
public enum TLAError: Error, Hashable, Sendable, CustomStringConvertible {
    case limit(LimitError)
    case lexError(range: ByteRange, message: String)
    case parseError(range: ByteRange, message: String)
    case configError(line: Int, message: String)
    case evalError(String)

    public var description: String {
        switch self {
            case .limit(let error): error.description
            case .lexError(let range, let message): "lex error at \(range.start): \(message)"
            case .parseError(let range, let message): "parse error at \(range.start): \(message)"
            case .configError(let line, let message): "config line \(line): \(message)"
            case .evalError(let message): "evaluation error: \(message)"
        }
    }
}
