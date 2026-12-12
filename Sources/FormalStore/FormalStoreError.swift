public import FormalSupport

/// Typed errors raised by ``FormalContainer`` and ``WritableFileMap`` (Roadmap 0041).
public enum FormalStoreError: Error, Equatable, Sendable {
    case invalidMagic
    case unsupportedVersion(UInt32)
    case truncated(expected: Int, actual: Int)
    case corruptHeader
    case corruptSection(name: String, expectedCRC: UInt32, actualCRC: UInt32)
    case ioError(String)
    case mmapFailed(String)
    case outOfBounds(offset: Int, length: Int, capacity: Int)
    case limit(LimitError)
}
