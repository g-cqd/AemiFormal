public import FormalKernels

/// A canonical assignment of every module state variable to a ``TLAValue``.
public struct TLAState: Hashable, Sendable, CustomStringConvertible {
    public let values: [String: TLAValue]

    public init(_ values: [String: TLAValue]) {
        self.values = values
    }

    public subscript(_ name: String) -> TLAValue? {
        values[name]
    }

    /// Computes the portable 128-bit SIMD state fingerprint via direct binary encoding (zero String formatting).
    public var fingerprint128: Fingerprint128 {
        var buf: [UInt8] = []
        buf.reserveCapacity(values.count * 24)
        for key in values.keys.sorted() {
            if let val = values[key] {
                buf.append(0xFE)
                buf.append(contentsOf: key.utf8)
                buf.append(0xFF)
                val.appendCanonicalBytes(to: &buf)
            }
        }
        return Fingerprint128.hash(buf)
    }

    /// Fast-path 128-bit SIMD fingerprint using a pre-sorted `variableOrder` and reusable scratch buffer
    /// (zero key sorting, zero heap allocations per state in BFS hot loops).
    public func fingerprint128(variableOrder: [String], scratch: inout [UInt8]) -> Fingerprint128 {
        scratch.removeAll(keepingCapacity: true)
        for key in variableOrder {
            if let val = values[key] {
                scratch.append(0xFE)
                scratch.append(contentsOf: key.utf8)
                scratch.append(0xFF)
                val.appendCanonicalBytes(to: &scratch)
            }
        }
        return Fingerprint128.hash(scratch)
    }

    /// Zero-dictionary, zero-String 128-bit SIMD fingerprint directly over a dense variable slot array.
    public static func fingerprint128(slots: [TLAValue], scratch: inout [UInt8]) -> Fingerprint128 {
        scratch.removeAll(keepingCapacity: true)
        for val in slots {
            val.appendCanonicalBytes(to: &scratch)
        }
        return Fingerprint128.hash(scratch)
    }

    /// Materializes a `TLAState` dictionary from dense variable slots (used only for counterexample traces).
    public static func fromSlots(_ slots: [TLAValue], variableNames: [String]) -> TLAState {
        var dict: [String: TLAValue] = [:]
        dict.reserveCapacity(variableNames.count)
        for i in 0 ..< min(slots.count, variableNames.count) {
            dict[variableNames[i]] = slots[i]
        }
        return TLAState(dict)
    }

    public var description: String {
        let parts = values.keys.sorted()
            .compactMap { key in
                values[key].map { "\(key) = \($0)" }
            }
        return "/\\ " + parts.joined(separator: " /\\ ")
    }
}
