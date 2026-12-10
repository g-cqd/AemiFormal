/// A canonical TLA+ value (ADR-0007: exact canonical equality and hashing; zero host recursion).
public enum TLAValue: Hashable, Sendable, CustomStringConvertible {
    case bool(Bool)
    case int(Int)
    case string(String)
    /// Elements stored in canonical deduplicated order.
    case set([TLAValue])
    case tuple([TLAValue])
    /// Fields stored sorted by key name.
    case record([Field])

    public struct Field: Hashable, Sendable {
        public let key: String
        public let value: TLAValue

        public init(key: String, value: TLAValue) {
            self.key = key
            self.value = value
        }
    }

    /// Constructs a canonical deduplicated set sorted by canonical string key.
    public static func makeSet(_ elements: [TLAValue]) -> TLAValue {
        var seen: Set<TLAValue> = []
        var unique: [TLAValue] = []
        unique.reserveCapacity(elements.count)
        for elem in elements where seen.insert(elem).inserted {
            unique.append(elem)
        }
        unique.sort { $0.canonicalSortKey < $1.canonicalSortKey }
        return .set(unique)
    }

    /// Constructs a canonical record with fields sorted by key name.
    public static func makeRecord(_ pairs: [(String, TLAValue)]) -> TLAValue {
        var map: [String: TLAValue] = [:]
        for (k, v) in pairs { map[k] = v }
        let sorted = map.keys.sorted()
            .compactMap { key in
                map[key].map { Field(key: key, value: $0) }
            }
        return .record(sorted)
    }

    /// Iterative canonical display string (explicit stack, zero recursion).
    public var description: String {
        enum Item {
            case value(TLAValue)
            case text(String)
        }
        var stack: [Item] = [.value(self)]
        var out = ""
        while let item = stack.popLast() {
            switch item {
                case .text(let s):
                    out += s
                case .value(let v):
                    switch v {
                        case .bool(let b):
                            out += b ? "TRUE" : "FALSE"
                        case .int(let n):
                            out += "\(n)"
                        case .string(let s):
                            out += "\"\(s)\""
                        case .set(let elems):
                            stack.append(.text("}"))
                            for idx in stride(from: elems.count - 1, through: 0, by: -1) {
                                stack.append(.value(elems[idx]))
                                if idx > 0 { stack.append(.text(", ")) }
                            }
                            stack.append(.text("{"))
                        case .tuple(let elems):
                            stack.append(.text(">>"))
                            for idx in stride(from: elems.count - 1, through: 0, by: -1) {
                                stack.append(.value(elems[idx]))
                                if idx > 0 { stack.append(.text(", ")) }
                            }
                            stack.append(.text("<<"))
                        case .record(let fields):
                            stack.append(.text("]"))
                            for idx in stride(from: fields.count - 1, through: 0, by: -1) {
                                stack.append(.value(fields[idx].value))
                                stack.append(.text("\(fields[idx].key) |-> "))
                                if idx > 0 { stack.append(.text(", ")) }
                            }
                            stack.append(.text("["))
                    }
            }
        }
        return out
    }

    private var canonicalSortKey: String {
        switch self {
            case .bool(let b): b ? "0:1" : "0:0"
            case .int(let n):
                // Sign-flipped fixed-width hex key orders negative ints before positive ints.
                "1:\(String(UInt64(bitPattern: Int64(n)) ^ (1 << 63), radix: 16))"
            case .string(let s): "2:\(s)"
            case .set: "3:\(description)"
            case .tuple: "4:\(description)"
            case .record: "5:\(description)"
        }
    }
}
