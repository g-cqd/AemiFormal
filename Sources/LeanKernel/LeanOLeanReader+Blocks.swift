internal import FormalSupport

extension LeanOLeanReader {
    static func registerBlocks(
        _ ordered: [(decl: LeanDeclaration, isUnsafe: Bool)],
        state: inout DecodeState
    ) {
        var blockIDs: [LeanExactName: Int] = [:]
        for item in ordered {
            let owner: String?
            switch item.decl {
                case .inductive(let info): owner = info.name
                case .constructor(let info): owner = info.inductiveName
                case .recursor(let info): owner = info.inductiveName
                default: owner = nil
            }
            guard let owner else { continue }
            let key = Self.blockKey(of: owner, inductiveAll: state.inductiveAll)
            if blockIDs[key] == nil {
                blockIDs[key] = state.env.nextInductiveBlockID
                state.env.nextInductiveBlockID += 1
            }
            var mutuals: Set<LeanExactName>?
            if case .inductive(let info) = item.decl, let all = state.inductiveAll[LeanExactName(info.name)],
                all.count >= 2
            {
                mutuals = Set(all.map(LeanExactName.init))
            }
            state.env.registerInductiveBlock(name: item.decl.name, blockID: blockIDs[key] ?? 0, mutuals: mutuals)
        }
    }

    /// Derives `X` from a recursor name `X.rec` / `X.rec_<digits>` byte-exactly (mutual blocks: each member owns its recursor).
    static func recursorInductiveName(_ recName: String) -> String? {
        let bytes = Array(recName.utf8)
        var end = bytes.count
        while end > 0, bytes[end - 1] >= 0x30, bytes[end - 1] <= 0x39 { end -= 1 }
        let tail: [UInt8]
        if end < bytes.count, end > 0, bytes[end - 1] == 0x5F {  // `_<digits>`
            let stem = Array(bytes[0 ..< (end - 1)])
            tail = Array(".rec".utf8)
            guard stem.count > tail.count, Array(stem.suffix(tail.count)) == tail else { return nil }
            return String(decoding: stem.dropLast(tail.count), as: UTF8.self)
        }
        tail = Array(".rec".utf8)
        guard bytes.count > tail.count, Array(bytes.suffix(tail.count)) == tail else { return nil }
        return String(decoding: bytes.dropLast(tail.count), as: UTF8.self)
    }
}
