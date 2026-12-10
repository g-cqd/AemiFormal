internal import FormalKernels

/// Maps UTF-8 byte offsets to 1-based `(line, column)` positions in O(log lines) time.
public struct LineMap: Hashable, Sendable {
    public struct Position: Hashable, Sendable {
        public let line: Int
        public let column: Int

        public init(line: Int, column: Int) {
            self.line = line
            self.column = column
        }
    }

    private let lineStarts: [Int]
    public let byteCount: Int

    public init(bytes: [UInt8]) {
        self.lineStarts = ByteScanner.lineStarts(in: bytes)
        self.byteCount = bytes.count
    }

    public init(text: String) {
        self.init(bytes: [UInt8](text.utf8))
    }

    public var lineCount: Int { lineStarts.count }

    /// Overflow-free binary-search midpoint for non-negative array bounds.
    /// @fc:proof realizes smt2:searchMidpoint
    /// @fc:spec requires: lo >= 0
    /// @fc:spec requires: lo <= hi
    /// @fc:spec ensures: result >= lo
    /// @fc:spec ensures: result <= hi
    public static func searchMidpoint(lo: Int, hi: Int) -> Int {
        lo + ((hi - lo) >> 1)
    }

    /// Clamps a raw byte offset into `0 ... count`.
    /// @fc:proof realizes smt2:clampOffset
    /// @fc:spec requires: count >= 0
    /// @fc:spec ensures: result >= 0
    /// @fc:spec ensures: result <= count
    public static func clampOffset(_ offset: Int, count: Int) -> Int {
        if offset < 0 {
            return 0
        }
        if offset > count {
            return count
        }
        return offset
    }

    /// Returns the 1-based line and UTF-8 byte column of `offset`.
    public func position(of offset: Int) -> Position {
        let clamped = Self.clampOffset(offset, count: byteCount)
        var lo = 0
        var hi = lineStarts.count - 1
        while lo < hi {
            let mid = Self.searchMidpoint(lo: lo, hi: hi) + 1
            if lineStarts[mid] <= clamped {
                lo = mid
            } else {
                hi = mid - 1
            }
        }
        return Position(line: lo + 1, column: clamped - lineStarts[lo] + 1)
    }
}
