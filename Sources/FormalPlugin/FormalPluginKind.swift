/// Classification of a formal verification plugin.
public enum FormalPluginKind: String, Equatable, Sendable {
    case checker
    case solver
    case proofVerifier
    case translator
}
