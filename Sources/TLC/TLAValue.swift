/// A canonical TLA+ value (ADR-0007: exact canonical equality and hashing; zero host recursion).
public enum TLAValue: Hashable, Sendable, CustomStringConvertible {
    public struct Field: Hashable, Sendable {
        public let key: String
        public let value: TLAValue

        public init(key: String, value: TLAValue) {
            self.key = key
            self.value = value
        }
    }

    public struct Entry: Hashable, Sendable {
        public let key: TLAValue
        public let value: TLAValue

        public init(key: TLAValue, value: TLAValue) {
            self.key = key
            self.value = value
        }
    }

    case bool(Bool)
    case int(Int)
    case string(String)
    /// Elements stored in canonical deduplicated order.
    case set([TLAValue])
    case tuple([TLAValue])
    /// Fields stored sorted by key name.
    case record([Field])
    /// Finite function mapping keys to values, stored sorted by key canonical sort key.
    case function([Entry])
    /// Lazy function space `[domain -> codomain]` for O(|domain|) membership checks (`f \in [D -> C]`).
    case funcSet(domain: [TLAValue], codomain: [TLAValue])

    /// Constructs a canonical deduplicated set sorted by canonical string key.
    public static func makeSet(_ elements: [TLAValue]) -> TLAValue {
        var seen: Set<TLAValue> = []
        var unique: [TLAValue] = []
        unique.reserveCapacity(elements.count)
        for elem in elements where seen.insert(elem).inserted { unique.append(elem) }
        unique.sort { compare($0, $1) < 0 }
        return .set(unique)
    }

    /// Returns `(key, value)` entries if this value is any TLA+ function (`.function`, `.tuple`, or `.record`).
    public var functionEntries: [Entry]? {
        switch self {
            case .function(let entries):
                return entries
            case .tuple(let elems):
                return elems.enumerated().map { Entry(key: .int($0.offset + 1), value: $0.element) }
            case .record(let fields):
                return fields.map { Entry(key: .string($0.key), value: $0.value) }
            default:
                return nil
        }
    }
    /// Constructs a canonical record with fields sorted by key name (empty record canonicalizes to `<<>>`).
    public static func makeRecord(_ pairs: [(String, TLAValue)]) -> TLAValue {
        if pairs.isEmpty { return .tuple([]) }
        var map: [String: TLAValue] = [:]
        for (k, v) in pairs { map[k] = v }
        return .record(map.keys.sorted().compactMap { key in map[key].map { Field(key: key, value: $0) } })
    }

    /// Constructs a canonical finite function sorted by key.
    /// In TLA+, tuples (`1..n`), records (string domains), and finite functions are all functions!
    /// Canonicalizing `1..n`-keyed functions to `.tuple` and all-string-keyed functions to `.record`
    /// guarantees `<<1, 2>> = [i \in 1..2 |-> i]`, `[a |-> 1] = [k \in {"a"} |-> 1]`,
    /// `<<>> = [x \in {} |-> x]`, and exact set deduplication / `funcSet` membership (Report #14 B).
    public static func makeFunction(_ pairs: [(TLAValue, TLAValue)]) -> TLAValue {
        if pairs.isEmpty { return .tuple([]) }
        var map: [TLAValue: TLAValue] = [:]
        map.reserveCapacity(pairs.count)
        for (k, v) in pairs { map[k] = v }
        let n = map.count
        var allContiguousInts = true
        var tupleVals = [TLAValue](repeating: .bool(false), count: n)
        var allStrings = true
        for (k, v) in map {
            if case .int(let idx) = k, idx >= 1, idx <= n {
                tupleVals[idx - 1] = v
                allStrings = false
            } else {
                allContiguousInts = false
                if case .string = k {
                    // keep checking allStrings
                } else {
                    allStrings = false
                }
            }
        }
        if allContiguousInts { return .tuple(tupleVals) }
        if allStrings {
            var strPairs: [(String, TLAValue)] = []
            strPairs.reserveCapacity(n)
            for (k, v) in map {
                if case .string(let s) = k { strPairs.append((s, v)) }
            }
            return .makeRecord(strPairs)
        }
        let entries = map.map { Entry(key: $0.key, value: $0.value) }
            .sorted { compare($0.key, $1.key) < 0 }
        return .function(entries)
    }

    private enum DisplayItem {
        case value(TLAValue)
        case text(String)
    }

    private func pushDelimited(_ elems: [TLAValue], open: String, close: String, onto stack: inout [DisplayItem]) {
        stack.append(.text(close))
        for idx in stride(from: elems.count - 1, through: 0, by: -1) {
            stack.append(.value(elems[idx]))
            if idx > 0 { stack.append(.text(", ")) }
        }
        stack.append(.text(open))
    }

    /// Iterative canonical display string (explicit stack, zero recursion).
    public var description: String {
        var stack: [DisplayItem] = [.value(self)]
        var out = ""
        while let item = stack.popLast() {
            switch item {
                case .text(let s):
                    out += s
                case .value(let v):
                    switch v {
                        case .bool(let b): out += b ? "TRUE" : "FALSE"
                        case .int(let n): out += "\(n)"
                        case .string(let s): out += "\"\(s)\""
                        case .set(let elems): pushDelimited(elems, open: "{", close: "}", onto: &stack)
                        case .tuple(let elems): pushDelimited(elems, open: "<<", close: ">>", onto: &stack)
                        case .record(let fields):
                            stack.append(.text("]"))
                            for idx in stride(from: fields.count - 1, through: 0, by: -1) {
                                stack.append(.value(fields[idx].value))
                                stack.append(.text("\(fields[idx].key) |-> "))
                                if idx > 0 { stack.append(.text(", ")) }
                            }
                            stack.append(.text("["))
                        case .function(let entries):
                            stack.append(.text(")"))
                            for idx in stride(from: entries.count - 1, through: 0, by: -1) {
                                stack.append(.value(entries[idx].value))
                                stack.append(.text(" :> "))
                                stack.append(.value(entries[idx].key))
                                if idx > 0 { stack.append(.text(" @@ ")) }
                            }
                            stack.append(.text("("))
                        case .funcSet(let domain, let codomain):
                            stack.append(.text("]"))
                            pushDelimited(codomain, open: "{", close: "}", onto: &stack)
                            stack.append(.text(" -> "))
                            pushDelimited(domain, open: "{", close: "}", onto: &stack)
                            stack.append(.text("["))
                    }
            }
        }
        return out
    }
}
