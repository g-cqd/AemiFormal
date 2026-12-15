public import FormalSupport

extension LeanEnvironment {
    /// Iteratively simplifies a universe level into canonical `(baseParam?, offset)` terms
    /// for sound level comparison and instantiation.
    public struct NormalLevel: Hashable, Sendable {
        /// Concrete floor (`0` for `zero`, `k` for `succ^k zero`).
        public var constant: Int
        /// Parameter offsets: `param -> k` represents `param + k`.
        public var params: [String: Int]

        public init(constant: Int = 0, params: [String: Int] = [:]) {
            self.constant = constant
            self.params = params
        }

        /// Whether `self` is guaranteed `>= 1` for all parameter assignments.
        public var isNonZero: Bool {
            if constant > 0 {
                return true
            }
            for offset in params.values where offset > 0 {
                return true
            }
            return false
        }

        public var isZero: Bool {
            constant == 0 && params.isEmpty
        }

        public static func max(_ lhs: NormalLevel, _ rhs: NormalLevel) -> NormalLevel {
            var merged = lhs.params
            for (name, offset) in rhs.params {
                merged[name] = LeanLevel.levelMax(merged[name] ?? 0, offset)
            }
            return NormalLevel(constant: LeanLevel.levelMax(lhs.constant, rhs.constant), params: merged)
        }
    }

    /// Iteratively evaluates a universe level into its normalized representation (no recursion).
    public func normalizeLevel(_ levelID: Int, budget: inout Budget) throws(LeanError) -> NormalLevel {
        enum Frame {
            case eval(Int)
            case succ
            case max
            case imax
        }
        var stack: [Frame] = [.eval(levelID)]
        var results: [NormalLevel] = []

        while let frame = stack.popLast() {
            do {
                try budget.consumeSteps(operation: "LeanEnvironment.normalizeLevel")
                try budget.checkDepth(stack.count, operation: "LeanEnvironment.normalizeLevel")
            } catch {
                throw .limit(error)
            }
            switch frame {
                case .eval(let id):
                    switch try level(id) {
                        case .zero:
                            results.append(NormalLevel(constant: 0))
                        case .param(let name):
                            results.append(NormalLevel(constant: 0, params: [name: 0]))
                        case .succ(let inner):
                            stack.append(.succ)
                            stack.append(.eval(inner))
                        case .max(let lhs, let rhs):
                            stack.append(.max)
                            stack.append(.eval(rhs))
                            stack.append(.eval(lhs))
                        case .imax(let lhs, let rhs):
                            stack.append(.imax)
                            stack.append(.eval(rhs))
                            stack.append(.eval(lhs))
                    }
                case .succ:
                    guard var top = results.popLast() else {
                        throw .invalidIndex(kind: "level-stack", index: 0)
                    }
                    guard top.constant < Int.max else {
                        throw .limit(
                            LimitError(kind: .depth, limit: Int.max, operation: "LeanEnvironment.normalizeLevel")
                        )
                    }
                    top.constant = LeanLevel.levelSucc(top.constant)
                    for key in top.params.keys {
                        if let cur = top.params[key], cur < Int.max {
                            top.params[key] = LeanLevel.levelSucc(cur)
                        }
                    }
                    results.append(top)
                case .max:
                    guard let rhs = results.popLast(), let lhs = results.popLast() else {
                        throw .invalidIndex(kind: "level-stack", index: 0)
                    }
                    results.append(NormalLevel.max(lhs, rhs))
                case .imax:
                    guard let rhs = results.popLast(), let lhs = results.popLast() else {
                        throw .invalidIndex(kind: "level-stack", index: 0)
                    }
                    if rhs.isZero {
                        results.append(NormalLevel(constant: 0))
                    } else if rhs.isNonZero {
                        results.append(NormalLevel.max(lhs, rhs))
                    } else if lhs.params.isEmpty && lhs.constant <= 1 {
                        results.append(rhs)
                    } else if lhs == rhs {
                        results.append(lhs)
                    } else if lhs.params.isEmpty && rhs.params.isEmpty {
                        results.append(NormalLevel(constant: LeanLevel.levelIMax(lhs.constant, rhs.constant)))
                    } else {
                        // Sound fallback when rhs is a bare universe parameter: preserve parameter sensitivity.
                        results.append(NormalLevel.max(lhs, rhs))
                    }
            }
        }
        guard let final = results.last else {
            throw .invalidIndex(kind: "level", index: levelID)
        }
        return final
    }

    public func isLevelEquiv(_ lhs: Int, _ rhs: Int, budget: inout Budget) throws(LeanError) -> Bool {
        if lhs == rhs {
            return true
        }
        let normA = try normalizeLevel(lhs, budget: &budget)
        let normB = try normalizeLevel(rhs, budget: &budget)
        return normA == normB
    }

    /// Returns `true` iff `lhs <= rhs` universally across all assignments to universe parameters (RT2-LK2).
    public func isLevelLeq(_ lhs: Int, _ rhs: Int, budget: inout Budget) throws(LeanError) -> Bool {
        if lhs == rhs { return true }
        let normA = try normalizeLevel(lhs, budget: &budget)
        let normB = try normalizeLevel(rhs, budget: &budget)
        if normA.constant > normB.constant { return false }
        for (p, offA) in normA.params {
            guard let offB = normB.params[p], offA <= offB else { return false }
        }
        return true
    }

    /// Iteratively substitutes universe parameters in `levelID`.
    public mutating func instantiateLevel(
        _ levelID: Int,
        subst: [String: Int],
        budget: inout Budget
    ) throws(LeanError) -> Int {
        guard !subst.isEmpty, levelID > 0 else { return levelID }
        if !hasLevelParam(levelID) { return levelID }
        if case .param(let name) = try level(levelID) {
            return subst[name] ?? levelID
        }
        enum Frame {
            case visit(Int)
            case buildSucc
            case buildMax
            case buildIMax
        }
        var stack: [Frame] = [.visit(levelID)]
        var results: [Int] = []
        while let frame = stack.popLast() {
            do {
                try budget.consumeSteps(operation: "LeanEnvironment.instantiateLevel")
                try budget.checkDepth(stack.count, operation: "LeanEnvironment.instantiateLevel")
            } catch {
                throw .limit(error)
            }
            switch frame {
                case .visit(let id):
                    switch try level(id) {
                        case .zero:
                            results.append(id)
                        case .param(let name):
                            results.append(subst[name] ?? id)
                        case .succ(let inner):
                            stack.append(.buildSucc)
                            stack.append(.visit(inner))
                        case .max(let a, let b):
                            stack.append(.buildMax)
                            stack.append(.visit(b))
                            stack.append(.visit(a))
                        case .imax(let a, let b):
                            stack.append(.buildIMax)
                            stack.append(.visit(b))
                            stack.append(.visit(a))
                    }
                case .buildSucc:
                    guard let inner = results.popLast() else { throw .invalidIndex(kind: "level", index: 0) }
                    results.append(try internLevel(.succ(inner), budget: &budget))
                case .buildMax:
                    guard let b = results.popLast(), let a = results.popLast() else {
                        throw .invalidIndex(kind: "level", index: 0)
                    }
                    results.append(try internLevel(.max(a, b), budget: &budget))
                case .buildIMax:
                    guard let b = results.popLast(), let a = results.popLast() else {
                        throw .invalidIndex(kind: "level", index: 0)
                    }
                    results.append(try internLevel(.imax(a, b), budget: &budget))
            }
        }
        guard let out = results.last else { throw .invalidIndex(kind: "level", index: levelID) }
        return out
    }
}
