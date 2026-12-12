/// Outcome of a resumable ``TLCChecker`` BFS run (Roadmap 0015).
public enum TLCCheckpointOutcome: Equatable, Sendable {
    case completed(TLCResult)
    case checkpointed(TLCCheckpoint)
}
