public import FormalSupport

extension LeanOLeanReader {
    static let mpzTag: UInt8 = 250

    /// Reads an unsigned `Nat` value (unboxed scalar or GMP/MPZ object tag `250`).
    public func readNat(_ value: Value, budget: inout Budget) throws(LeanError) -> BigNat {
        switch value {
            case .scalar(let n):
                return BigNat(n)
            case .object(let off):
                do { try budget.consumeSteps(operation: "LeanOLeanReader.readNat") } catch { throw .limit(error) }
                guard off >= Self.headerByteCount + 8, off + 24 <= bytes.count, (off & 7) == 0 else {
                    throw .parseError(line: 0, message: "invalid MPZ object offset \(off)")
                }
                guard bytes[off + 7] == Self.mpzTag else {
                    throw .parseError(line: 0, message: "expected MPZ tag 250 for boxed Nat, found \(bytes[off + 7])")
                }
                let rawSize = Int32(
                    bitPattern: UInt32(bytes[off + 12]) | (UInt32(bytes[off + 13]) << 8)
                        | (UInt32(bytes[off + 14]) << 16) | (UInt32(bytes[off + 15]) << 24)
                )
                let limbCount = Int(abs(rawSize))
                guard limbCount > 0, limbCount <= 1024 else {
                    throw .parseError(line: 0, message: "unsupported MPZ limb count \(limbCount)")
                }
                let ptrWord = Self.readUInt64LE(bytes, at: off + 16)
                let limbOff = try Self.relocatePointer(ptrWord, baseAddress: header.baseAddress, fileCount: bytes.count)
                guard limbOff + limbCount * 8 <= bytes.count else {
                    throw .parseError(line: 0, message: "MPZ limbs extend past EOF")
                }
                var acc = BigNat.zero
                let base2_64 = BigNat(UInt64.max).succ()
                for i in stride(from: limbCount - 1, through: 0, by: -1) {
                    let limb = Self.readUInt64LE(bytes, at: limbOff + i * 8)
                    acc = acc.mul(base2_64).add(BigNat(limb))
                }
                return acc
        }
    }

    /// Iteratively reads a Lean `List α` (`scalar(0)` = nil, ctor tag `1` = `cons head tail`).
    public func readList(_ value: Value, budget: inout Budget) throws(LeanError) -> [Value] {
        var out: [Value] = []
        var cur = value
        while true {
            do {
                try budget.consumeSteps(operation: "LeanOLeanReader.readList")
                try budget.checkDepth(out.count, operation: "LeanOLeanReader.readList")
            } catch { throw .limit(error) }
            switch cur {
                case .scalar(0):
                    return out
                case .scalar(let s):
                    throw .parseError(line: 0, message: "unexpected scalar \(s) while decoding Lean.List")
                case .object(let off):
                    let ctor = try readCtor(at: off, budget: &budget)
                    guard ctor.tag == 1, ctor.fields.count >= 2 else {
                        throw .parseError(line: 0, message: "malformed List.cons at \(off)")
                    }
                    out.append(ctor.fields[0])
                    cur = ctor.fields[1]
            }
        }
    }

    private enum LevelFrame {
        case visit(Value)
        case finishSucc(offset: Int)
        case finishMax(offset: Int, isIMax: Bool)
    }

    /// Iteratively decodes a `Lean.Level` DAG into `env`, memoizing object offsets in `levelMemo`.
    public func decodeLevel(
        _ value: Value,
        into env: inout LeanEnvironment,
        levelMemo: inout [Int: Int],
        budget: inout Budget
    ) throws(LeanError) -> Int {
        var stack: [LevelFrame] = [.visit(value)]
        var results: [Int] = []

        while let frame = stack.popLast() {
            do {
                try budget.consumeSteps(operation: "LeanOLeanReader.decodeLevel")
                try budget.checkDepth(stack.count, operation: "LeanOLeanReader.decodeLevel")
            } catch { throw .limit(error) }

            switch frame {
                case .visit(.scalar(0)):
                    results.append(0)
                case .visit(.scalar(let s)):
                    throw .parseError(line: 0, message: "unexpected scalar \(s) in Lean.Level")
                case .visit(.object(let off)):
                    if let cached = levelMemo[off] {
                        results.append(cached)
                        continue
                    }
                    let ctor = try readCtor(at: off, budget: &budget)
                    switch ctor.tag {
                        case 0:
                            levelMemo[off] = 0
                            results.append(0)
                        case 1 where ctor.fields.count >= 1:
                            stack.append(.finishSucc(offset: off))
                            stack.append(.visit(ctor.fields[0]))
                        case 2 where ctor.fields.count >= 2:
                            stack.append(.finishMax(offset: off, isIMax: false))
                            stack.append(.visit(ctor.fields[1]))
                            stack.append(.visit(ctor.fields[0]))
                        case 3 where ctor.fields.count >= 2:
                            stack.append(.finishMax(offset: off, isIMax: true))
                            stack.append(.visit(ctor.fields[1]))
                            stack.append(.visit(ctor.fields[0]))
                        case 4 where ctor.fields.count >= 1:
                            let name = try readName(ctor.fields[0], budget: &budget)
                            let id = try env.internLevel(.param(name), budget: &budget)
                            levelMemo[off] = id
                            results.append(id)
                        default:
                            throw .parseError(line: 0, message: "unsupported Lean.Level tag \(ctor.tag) at \(off)")
                    }
                case .finishSucc(let off):
                    guard let inner = results.popLast() else { throw .invalidIndex(kind: "olean-level", index: off) }
                    let id = try env.internLevel(.succ(inner), budget: &budget)
                    levelMemo[off] = id
                    results.append(id)
                case .finishMax(let off, let isIMax):
                    guard let rhs = results.popLast(), let lhs = results.popLast() else {
                        throw .invalidIndex(kind: "olean-level", index: off)
                    }
                    let id = try env.internLevel(isIMax ? .imax(lhs, rhs) : .max(lhs, rhs), budget: &budget)
                    levelMemo[off] = id
                    results.append(id)
            }
        }
        guard let finalID = results.last else { throw .invalidIndex(kind: "olean-level", index: 0) }
        return finalID
    }
}
