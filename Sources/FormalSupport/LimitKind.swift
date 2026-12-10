/// The resource dimension bounded by a ``Budget``.
public enum LimitKind: String, Hashable, Sendable {
    case steps
    case depth
    case bytes
    case nodes
    case states
}
