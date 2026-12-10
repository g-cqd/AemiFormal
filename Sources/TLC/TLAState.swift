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

    /// Computes the portable 128-bit SIMD state fingerprint over canonical variable assignments.
    public var fingerprint128: Fingerprint128 {
        Fingerprint128.hash([UInt8](description.utf8))
    }

    public var description: String {
        let parts = values.keys.sorted()
            .compactMap { key in
                values[key].map { "\(key) = \($0)" }
            }
        return "/\\ " + parts.joined(separator: " /\\ ")
    }
}
