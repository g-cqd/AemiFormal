/// Artifact language accepted by a ``FormalPlugin``.
public enum FormalArtifactKind: String, Equatable, Sendable {
    case tlaModule
    case smt2Script
    case plusCal
    case tlapsProof
}
