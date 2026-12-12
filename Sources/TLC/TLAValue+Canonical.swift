extension TLAValue {
    /// Zero-allocation iterative total ordering on canonical ``TLAValue``s (ADR-0003).
    public static func compare(_ lhs: TLAValue, _ rhs: TLAValue) -> Int {
        // Scalar fast path: zero heap allocation.
        switch (lhs, rhs) {
            case (.int(let x), .int(let y)):
                return x < y ? -1 : (x > y ? 1 : 0)
            case (.bool(let x), .bool(let y)):
                return x == y ? 0 : (x ? 1 : -1)
            case (.string(let x), .string(let y)):
                return x < y ? -1 : (x > y ? 1 : 0)
            default:
                let ta = lhs.typeTag
                let tb = rhs.typeTag
                if ta != tb { return ta < tb ? -1 : 1 }
        }
        return compareCompound(lhs, rhs)
    }

    private static func compareCompound(_ lhs: TLAValue, _ rhs: TLAValue) -> Int {
        var stack: [(TLAValue, TLAValue)] = [(lhs, rhs)]
        while let (a, b) = stack.popLast() {
            let ta = a.typeTag
            let tb = b.typeTag
            if ta != tb { return ta < tb ? -1 : 1 }
            switch (a, b) {
                case (.bool(let x), .bool(let y)):
                    if x != y { return x ? 1 : -1 }
                case (.int(let x), .int(let y)):
                    if x != y { return x < y ? -1 : 1 }
                case (.string(let x), .string(let y)):
                    if x != y { return x < y ? -1 : 1 }
                case (.set(let xs), .set(let ys)), (.tuple(let xs), .tuple(let ys)):
                    if xs.count != ys.count { return xs.count < ys.count ? -1 : 1 }
                    for i in stride(from: xs.count - 1, through: 0, by: -1) {
                        stack.append((xs[i], ys[i]))
                    }
                case (.record(let xs), .record(let ys)):
                    if xs.count != ys.count { return xs.count < ys.count ? -1 : 1 }
                    for i in stride(from: xs.count - 1, through: 0, by: -1) {
                        if xs[i].key != ys[i].key {
                            stack.append((.string(xs[i].key), .string(ys[i].key)))
                        } else {
                            stack.append((xs[i].value, ys[i].value))
                        }
                    }
                case (.function(let xs), .function(let ys)):
                    if xs.count != ys.count { return xs.count < ys.count ? -1 : 1 }
                    for i in stride(from: xs.count - 1, through: 0, by: -1) {
                        stack.append((xs[i].value, ys[i].value))
                        stack.append((xs[i].key, ys[i].key))
                    }
                case (.funcSet(let d1, let c1), .funcSet(let d2, let c2)):
                    stack.append((.set(c1), .set(c2)))
                    stack.append((.set(d1), .set(d2)))
                default:
                    break
            }
        }
        return 0
    }

    /// Appends a deterministic, collision-free binary encoding of this value directly into `buffer`
    /// with zero heap allocation for scalar values and zero String formatting (ADR-0003).
    @inline(__always)
    public func appendCanonicalBytes(to buffer: inout [UInt8]) {
        switch self {
            case .bool(let b):
                buffer.append(0x01)
                buffer.append(b ? 1 : 0)
            case .int(let n):
                buffer.append(0x02)
                appendLittleEndian(UInt64(bitPattern: Int64(n)), to: &buffer)
            case .string(let s):
                buffer.append(0x03)
                appendLittleEndian(UInt64(s.utf8.count), to: &buffer)
                buffer.append(contentsOf: s.utf8)
            default:
                appendCompoundCanonicalBytes(to: &buffer)
        }
    }

    private func appendCompoundCanonicalBytes(to buffer: inout [UInt8]) {
        var stack: [TLAValue] = [self]
        while let cur = stack.popLast() {
            switch cur {
                case .bool(let b):
                    buffer.append(0x01)
                    buffer.append(b ? 1 : 0)
                case .int(let n):
                    buffer.append(0x02)
                    appendLittleEndian(UInt64(bitPattern: Int64(n)), to: &buffer)
                case .string(let s):
                    buffer.append(0x03)
                    appendLittleEndian(UInt64(s.utf8.count), to: &buffer)
                    buffer.append(contentsOf: s.utf8)
                case .set(let elems):
                    buffer.append(0x04)
                    appendLittleEndian(UInt64(elems.count), to: &buffer)
                    for i in stride(from: elems.count - 1, through: 0, by: -1) {
                        stack.append(elems[i])
                    }
                case .tuple(let elems):
                    buffer.append(0x05)
                    appendLittleEndian(UInt64(elems.count), to: &buffer)
                    for i in stride(from: elems.count - 1, through: 0, by: -1) {
                        stack.append(elems[i])
                    }
                case .record(let fields):
                    buffer.append(0x06)
                    appendLittleEndian(UInt64(fields.count), to: &buffer)
                    for i in stride(from: fields.count - 1, through: 0, by: -1) {
                        stack.append(fields[i].value)
                        stack.append(.string(fields[i].key))
                    }
                case .function(let entries):
                    buffer.append(0x07)
                    appendLittleEndian(UInt64(entries.count), to: &buffer)
                    for i in stride(from: entries.count - 1, through: 0, by: -1) {
                        stack.append(entries[i].value)
                        stack.append(entries[i].key)
                    }
                case .funcSet(let domain, let codomain):
                    buffer.append(0x08)
                    stack.append(.set(codomain))
                    stack.append(.set(domain))
            }
        }
    }

    @inline(__always)
    private var typeTag: UInt8 {
        switch self {
            case .bool: 0
            case .int: 1
            case .string: 2
            case .set: 3
            case .tuple: 4
            case .record: 5
            case .function: 6
            case .funcSet: 7
        }
    }

    @inline(__always)
    private func appendLittleEndian(_ v: UInt64, to buffer: inout [UInt8]) {
        buffer.append(UInt8(truncatingIfNeeded: v))
        buffer.append(UInt8(truncatingIfNeeded: v >> 8))
        buffer.append(UInt8(truncatingIfNeeded: v >> 16))
        buffer.append(UInt8(truncatingIfNeeded: v >> 24))
        buffer.append(UInt8(truncatingIfNeeded: v >> 32))
        buffer.append(UInt8(truncatingIfNeeded: v >> 40))
        buffer.append(UInt8(truncatingIfNeeded: v >> 48))
        buffer.append(UInt8(truncatingIfNeeded: v >> 56))
    }
}
