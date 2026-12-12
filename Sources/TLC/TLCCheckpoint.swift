public import FormalKernels
public import FormalSupport
public import TLACore

/// Durable, checksummed snapshot of an in-progress ``TLCChecker`` BFS run (Roadmap 0015).
///
/// Captures the visited fingerprint set, BFS frontier queue, parent pointers (for shortest
/// counterexample trace reconstruction after resume), and statistics.
/// @fc:proof realizes tla:TLCCheckerBFS!Safe
public struct TLCCheckpoint: Equatable, Sendable {
    public struct Node: Equatable, Sendable {
        public let state: TLAState
        public let parent: Int?
        public let depth: Int
        public let fingerprint: Fingerprint128

        public init(state: TLAState, parent: Int?, depth: Int, fingerprint: Fingerprint128) {
            self.state = state
            self.parent = parent
            self.depth = depth
            self.fingerprint = fingerprint
        }
    }

    public static let magic: [UInt8] = [0x41, 0x46, 0x54, 0x43]  // "AFTC"
    public static let formatVersion: UInt32 = 1

    public let head: Int
    public let transitionsChecked: Int
    public let diameter: Int
    public let nodes: [Node]

    public init(head: Int, transitionsChecked: Int, diameter: Int, nodes: [Node]) {
        self.head = head
        self.transitionsChecked = transitionsChecked
        self.diameter = diameter
        self.nodes = nodes
    }

    /// @fc:proof realizes smt2:remainingFrontierCount
    /// @fc:spec requires: head >= 0
    /// @fc:spec requires: totalNodes >= head
    /// @fc:spec ensures: result >= 0
    /// @fc:spec ensures: result <= totalNodes
    /// @fc:spec ensures: head + result == totalNodes
    public static func remainingFrontierCount(head: Int, totalNodes: Int) -> Int {
        totalNodes - head
    }

    /// Serializes this checkpoint into a deterministic, checksummed binary container (zero recursion).
    public func encode() -> [UInt8] {
        var payload: [UInt8] = []
        payload.reserveCapacity(64 + nodes.count * 48)
        appendUInt64(UInt64(bitPattern: Int64(head)), to: &payload)
        appendUInt64(UInt64(bitPattern: Int64(transitionsChecked)), to: &payload)
        appendUInt64(UInt64(bitPattern: Int64(diameter)), to: &payload)
        appendUInt64(UInt64(nodes.count), to: &payload)

        for node in nodes {
            appendUInt64(node.fingerprint.lo, to: &payload)
            appendUInt64(node.fingerprint.hi, to: &payload)
            appendUInt64(UInt64(bitPattern: Int64(node.parent ?? -1)), to: &payload)
            appendUInt64(UInt64(bitPattern: Int64(node.depth)), to: &payload)
            let sortedKeys = node.state.values.keys.sorted()
            appendUInt64(UInt64(sortedKeys.count), to: &payload)
            for key in sortedKeys {
                appendString(key, to: &payload)
                if let val = node.state.values[key] {
                    encodeValue(val, to: &payload)
                }
            }
        }

        let checksum = Fingerprint128.hash(payload)
        var out: [UInt8] = []
        out.reserveCapacity(24 + payload.count)
        out.append(contentsOf: Self.magic)
        appendUInt32(Self.formatVersion, to: &out)
        appendUInt64(checksum.lo, to: &out)
        appendUInt64(checksum.hi, to: &out)
        out.append(contentsOf: payload)
        return out
    }

    /// Decodes and verifies a checkpoint container created by ``encode()``.
    public static func decode(_ bytes: [UInt8], budget: inout Budget) throws(TLAError) -> TLCCheckpoint {
        guard bytes.count >= 24 else {
            throw .evalError("checkpoint truncated: header shorter than 24 bytes")
        }
        guard bytes[0] == magic[0], bytes[1] == magic[1], bytes[2] == magic[2], bytes[3] == magic[3] else {
            throw .evalError("checkpoint invalid magic bytes")
        }
        var reader = ByteReader(bytes: bytes, offset: 4)
        let version = try reader.readUInt32()
        guard version == formatVersion else {
            throw .evalError("unsupported checkpoint format version \(version)")
        }
        let expectedLo = try reader.readUInt64()
        let expectedHi = try reader.readUInt64()
        let payload = Array(bytes[24...])
        let actual = Fingerprint128.hash(payload)
        guard actual.lo == expectedLo, actual.hi == expectedHi else {
            throw .evalError("checkpoint checksum mismatch (corrupted or truncated)")
        }

        let head = Int(Int64(bitPattern: try reader.readUInt64()))
        let transitions = Int(Int64(bitPattern: try reader.readUInt64()))
        let diameter = Int(Int64(bitPattern: try reader.readUInt64()))
        let nodeCount = Int(try reader.readUInt64())
        guard head >= 0, transitions >= 0, diameter >= 0, nodeCount >= 0, head <= nodeCount else {
            throw .evalError("checkpoint contains invalid BFS counters")
        }

        var nodes: [Node] = []
        nodes.reserveCapacity(min(nodeCount, 4096))
        for _ in 0 ..< nodeCount {
            do { try budget.consumeSteps(operation: "checkpoint.decode") } catch { throw .limit(error) }
            let lo = try reader.readUInt64()
            let hi = try reader.readUInt64()
            let rawParent = Int(Int64(bitPattern: try reader.readUInt64()))
            let parent: Int? = rawParent < 0 ? nil : rawParent
            let depth = Int(Int64(bitPattern: try reader.readUInt64()))
            let fieldCount = Int(try reader.readUInt64())
            var values: [String: TLAValue] = [:]
            values.reserveCapacity(fieldCount)
            for _ in 0 ..< fieldCount {
                let key = try reader.readString()
                values[key] = try decodeValue(&reader, budget: &budget)
            }
            nodes.append(
                Node(state: TLAState(values), parent: parent, depth: depth, fingerprint: Fingerprint128(lo: lo, hi: hi))
            )
        }
        return TLCCheckpoint(head: head, transitionsChecked: transitions, diameter: diameter, nodes: nodes)
    }
}
