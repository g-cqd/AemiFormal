/// Mutable runtime heap supporting Lean `IO.Ref`, thunk memoization, and captured `IO` output
/// (Roadmap 0021).
public struct LeanRuntimeHeap: Equatable, Sendable {
    public private(set) var refs: [LeanValue] = []
    public private(set) var thunkCache: [Int: LeanValue] = [:]
    public private(set) var stdoutLines: [String] = []
    private var nextThunkID = 1

    public init() {}

    public mutating func allocRef(_ initial: LeanValue) -> LeanValue {
        let id = refs.count
        refs.append(initial)
        return .ref(id)
    }

    public func readRef(_ id: Int) throws(LeanRuntimeError) -> LeanValue {
        guard id >= 0 && id < refs.count else { throw .invalidRef(id) }
        return refs[id]
    }

    public mutating func writeRef(_ id: Int, value: LeanValue) throws(LeanRuntimeError) {
        guard id >= 0 && id < refs.count else { throw .invalidRef(id) }
        refs[id] = value
    }

    public mutating func allocThunkID() -> Int {
        let id = nextThunkID
        nextThunkID += 1
        return id
    }

    public mutating func cacheThunk(id: Int, value: LeanValue) {
        thunkCache[id] = value
    }

    public mutating func appendOutput(_ line: String) {
        stdoutLines.append(line)
    }
}
