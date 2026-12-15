/// Bounded execution accounting shared by parsers, evaluators, kernel checkers, and model checkers.
///
/// Every non-trivial loop or stack growth consumes from a `Budget` so untrusted input cannot cause
/// unbounded work or stack exhaustion (ADR-0003).
public struct Budget: Hashable, Sendable {
    public var maxSteps: Int
    public var maxDepth: Int
    public var maxBytes: Int
    public var maxNodes: Int
    public var maxStates: Int
    @usableFromInline var _stepsUsed: Int
    public var stepsUsed: Int { _stepsUsed }

    public init(
        maxSteps: Int = 1_000_000,
        maxDepth: Int = 65_536,
        maxBytes: Int = 16 * 1024 * 1024,
        maxNodes: Int = 250_000,
        maxStates: Int = 250_000
    ) {
        self.maxSteps = max(0, maxSteps)
        self.maxDepth = max(0, maxDepth)
        self.maxBytes = max(0, maxBytes)
        self.maxNodes = max(0, maxNodes)
        self.maxStates = max(0, maxStates)
        self._stepsUsed = 0
    }

    /// Computes remaining step budget without underflow or overflow.
    /// @fc:proof realizes smt2:budgetRemaining
    /// @fc:spec requires: limit >= 0
    /// @fc:spec requires: used >= 0
    /// @fc:spec requires: used <= limit
    /// @fc:spec ensures: result >= 0
    /// @fc:spec ensures: result <= limit
    /// @fc:spec ensures: result + used == limit
    @inlinable
    public static func budgetRemaining(limit: Int, used: Int) -> Int {
        limit - used
    }

    /// Computes whether consuming `delta` steps stays within `limit` without signed overflow.
    /// @fc:proof realizes smt2:canConsumeSteps
    /// @fc:spec requires: limit >= 0
    /// @fc:spec requires: used >= 0
    /// @fc:spec requires: used <= limit
    /// @fc:spec requires: delta >= 0
    /// @fc:spec ensures: implies(result, delta <= limit - used)
    @inlinable
    public static func canConsumeSteps(limit: Int, used: Int, delta: Int) -> Bool {
        delta <= limit - used
    }

    /// Consumes `count` steps or throws ``LimitError`` before overflowing `maxSteps`.
    @inlinable
    public mutating func consumeSteps(_ count: Int = 1, operation: String) throws(LimitError) {
        guard count >= 0, Self.canConsumeSteps(limit: maxSteps, used: _stepsUsed, delta: count) else {
            throw LimitError(kind: .steps, limit: maxSteps, operation: operation)
        }
        _stepsUsed += count
    }

    /// Checks that `depth` stays within `maxDepth`.
    @inlinable
    public func checkDepth(_ depth: Int, operation: String) throws(LimitError) {
        guard depth <= maxDepth else {
            throw LimitError(kind: .depth, limit: maxDepth, operation: operation)
        }
    }

    /// Checks that `bytes` stays within `maxBytes`.
    @inlinable
    public func checkBytes(_ bytes: Int, operation: String) throws(LimitError) {
        guard bytes <= maxBytes else {
            throw LimitError(kind: .bytes, limit: maxBytes, operation: operation)
        }
    }

    /// Checks that `nodes` stays within `maxNodes`.
    @inlinable
    public func checkNodes(_ nodes: Int, operation: String) throws(LimitError) {
        guard nodes <= maxNodes else {
            throw LimitError(kind: .nodes, limit: maxNodes, operation: operation)
        }
    }

    /// Checks that `states` stays within `maxStates`.
    @inlinable
    public func checkStates(_ states: Int, operation: String) throws(LimitError) {
        guard states <= maxStates else {
            throw LimitError(kind: .states, limit: maxStates, operation: operation)
        }
    }

    /// Remaining steps before the budget trips.
    public var remainingSteps: Int {
        Self.budgetRemaining(limit: maxSteps, used: _stepsUsed)
    }
}
