internal import FormalSupport
internal import TLACore

extension TLCCheckpoint {
    struct ByteReader {
        let bytes: [UInt8]
        var offset: Int

        mutating func readByte() throws(TLAError) -> UInt8 {
            guard offset < bytes.count else { throw .evalError("checkpoint unexpected EOF") }
            let b = bytes[offset]
            offset += 1
            return b
        }

        mutating func readUInt32() throws(TLAError) -> UInt32 {
            guard offset + 4 <= bytes.count else { throw .evalError("checkpoint unexpected EOF") }
            var v: UInt32 = 0
            for i in 0 ..< 4 { v |= UInt32(bytes[offset + i]) << (i * 8) }
            offset += 4
            return v
        }

        mutating func readUInt64() throws(TLAError) -> UInt64 {
            guard offset + 8 <= bytes.count else { throw .evalError("checkpoint unexpected EOF") }
            var v: UInt64 = 0
            for i in 0 ..< 8 { v |= UInt64(bytes[offset + i]) << (i * 8) }
            offset += 8
            return v
        }

        mutating func readString() throws(TLAError) -> String {
            let len = Int(try readUInt64())
            guard len >= 0, offset + len <= bytes.count else { throw .evalError("checkpoint string truncated") }
            let slice = bytes[offset ..< (offset + len)]
            offset += len
            return String(decoding: slice, as: UTF8.self)
        }
    }

    private enum EncodeTask {
        case value(TLAValue)
        case string(String)
    }

    private enum DecodeFrame {
        case set(remaining: Int, acc: [TLAValue])
        case tuple(remaining: Int, acc: [TLAValue])
        case record(remaining: Int, keys: [String], acc: [TLAValue])
        case function(remaining: Int, acc: [TLAValue])
        case funcSet(domCount: Int, codCount: Int, acc: [TLAValue])
    }

    func appendUInt32(_ value: UInt32, to out: inout [UInt8]) {
        for i in 0 ..< 4 { out.append(UInt8(truncatingIfNeeded: value >> (i * 8))) }
    }

    func appendUInt64(_ value: UInt64, to out: inout [UInt8]) {
        for i in 0 ..< 8 { out.append(UInt8(truncatingIfNeeded: value >> (i * 8))) }
    }

    func appendString(_ value: String, to out: inout [UInt8]) {
        let utf8 = Array(value.utf8)
        appendUInt64(UInt64(utf8.count), to: &out)
        out.append(contentsOf: utf8)
    }

    func encodeValue(_ root: TLAValue, to out: inout [UInt8]) {
        var stack: [EncodeTask] = [.value(root)]
        while let task = stack.popLast() {
            switch task {
                case .string(let s):
                    appendString(s, to: &out)
                case .value(let val):
                    encodeSingleValue(val, to: &out, stack: &stack)
            }
        }
    }

    private func encodeSingleValue(_ val: TLAValue, to out: inout [UInt8], stack: inout [EncodeTask]) {
        switch val {
            case .bool(let b):
                out.append(0)
                out.append(b ? 1 : 0)
            case .int(let n):
                out.append(1)
                appendUInt64(UInt64(bitPattern: Int64(n)), to: &out)
            case .string(let s):
                out.append(2)
                appendString(s, to: &out)
            case .set(let elems):
                out.append(3)
                appendUInt64(UInt64(elems.count), to: &out)
                for e in elems.reversed() { stack.append(.value(e)) }
            case .tuple(let elems):
                out.append(4)
                appendUInt64(UInt64(elems.count), to: &out)
                for e in elems.reversed() { stack.append(.value(e)) }
            case .record(let fields):
                out.append(5)
                appendUInt64(UInt64(fields.count), to: &out)
                for f in fields { appendString(f.key, to: &out) }
                for f in fields.reversed() { stack.append(.value(f.value)) }
            case .function(let entries):
                out.append(6)
                appendUInt64(UInt64(entries.count), to: &out)
                for e in entries.reversed() {
                    stack.append(.value(e.value))
                    stack.append(.value(e.key))
                }
            case .funcSet(let dom, let cod):
                out.append(7)
                appendUInt64(UInt64(dom.count), to: &out)
                appendUInt64(UInt64(cod.count), to: &out)
                for c in cod.reversed() { stack.append(.value(c)) }
                for d in dom.reversed() { stack.append(.value(d)) }
        }
    }

    static func decodeValue(_ reader: inout ByteReader, budget: inout Budget) throws(TLAError) -> TLAValue {
        var frames: [DecodeFrame] = []
        while true {
            do { try budget.consumeSteps(operation: "checkpoint.decodeValue") } catch { throw .limit(error) }
            let leaf = try readLeafOrPushFrame(&reader, frames: &frames)
            guard var completed = leaf else { continue }
            while let top = frames.popLast() {
                guard let built = advanceDecodeFrame(top, with: completed, frames: &frames) else {
                    break
                }
                completed = built
            }
            if frames.isEmpty { return completed }
        }
    }

    private static func readLeafOrPushFrame(
        _ reader: inout ByteReader,
        frames: inout [DecodeFrame]
    ) throws(TLAError) -> TLAValue? {
        let tag = try reader.readByte()
        switch tag {
            case 0: return .bool(try reader.readByte() != 0)
            case 1: return .int(Int(Int64(bitPattern: try reader.readUInt64())))
            case 2: return .string(try reader.readString())
            case 3:
                let n = Int(try reader.readUInt64())
                if n == 0 { return .set([]) }
                frames.append(.set(remaining: n, acc: []))
                return nil
            case 4:
                let n = Int(try reader.readUInt64())
                if n == 0 { return .tuple([]) }
                frames.append(.tuple(remaining: n, acc: []))
                return nil
            case 5:
                let n = Int(try reader.readUInt64())
                var keys: [String] = []
                keys.reserveCapacity(n)
                for _ in 0 ..< n { keys.append(try reader.readString()) }
                if n == 0 { return .record([]) }
                frames.append(.record(remaining: n, keys: keys, acc: []))
                return nil
            case 6:
                let n = Int(try reader.readUInt64())
                if n == 0 { return .function([]) }
                frames.append(.function(remaining: n * 2, acc: []))
                return nil
            case 7:
                let domCount = Int(try reader.readUInt64())
                let codCount = Int(try reader.readUInt64())
                if domCount + codCount == 0 { return .funcSet(domain: [], codomain: []) }
                frames.append(.funcSet(domCount: domCount, codCount: codCount, acc: []))
                return nil
            default:
                throw .evalError("checkpoint unknown value tag \(tag)")
        }
    }

    private static func advanceDecodeFrame(
        _ frame: DecodeFrame,
        with value: TLAValue,
        frames: inout [DecodeFrame]
    ) -> TLAValue? {
        switch frame {
            case .set(let rem, var acc):
                acc.append(value)
                if rem == 1 { return .set(acc) }
                frames.append(.set(remaining: rem - 1, acc: acc))
                return nil
            case .tuple(let rem, var acc):
                acc.append(value)
                if rem == 1 { return .tuple(acc) }
                frames.append(.tuple(remaining: rem - 1, acc: acc))
                return nil
            case .record(let rem, let keys, var acc):
                acc.append(value)
                if rem == 1 {
                    let fields = zip(keys, acc).map { TLAValue.Field(key: $0, value: $1) }
                    return .record(fields)
                }
                frames.append(.record(remaining: rem - 1, keys: keys, acc: acc))
                return nil
            case .function(let rem, var acc):
                acc.append(value)
                if rem == 1 {
                    var entries: [TLAValue.Entry] = []
                    var idx = 0
                    while idx + 1 < acc.count {
                        entries.append(TLAValue.Entry(key: acc[idx], value: acc[idx + 1]))
                        idx += 2
                    }
                    return .function(entries)
                }
                frames.append(.function(remaining: rem - 1, acc: acc))
                return nil
            case .funcSet(let domCount, let codCount, var acc):
                acc.append(value)
                if acc.count == domCount + codCount {
                    return .funcSet(
                        domain: Array(acc[0 ..< domCount]),
                        codomain: Array(acc[domCount ..< (domCount + codCount)])
                    )
                }
                frames.append(.funcSet(domCount: domCount, codCount: codCount, acc: acc))
                return nil
        }
    }
}
