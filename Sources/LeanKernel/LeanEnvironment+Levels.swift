public import FormalSupport

extension LeanEnvironment {
    /// Canonical normal form of a universe level without unresolved `imax` RHS parameters.
    /// Uses byte-exact UTF-8 keys (`exactParams`) so NFC/NFD universe parameters never merge (Report #22 §1).
    public struct NormalLevel: Hashable, Sendable {
        /// Concrete floor (`0` for `zero`, `k` for `succ^k zero`).
        public var constant: Int
        /// Parameter offsets keyed by byte-exact UTF-8 name: `param -> k` represents `param + k`.
        internal var exactParams: [LeanExactName: Int]

        public var params: [String: Int] {
            var out: [String: Int] = [:]
            out.reserveCapacity(exactParams.count)
            for (k, v) in exactParams { out[k.raw] = v }
            return out
        }

        public init(constant: Int = 0, params: [String: Int] = [:]) {
            self.constant = constant
            var exact: [LeanExactName: Int] = [:]
            exact.reserveCapacity(params.count)
            for (k, v) in params { exact[LeanExactName(k)] = v }
            self.exactParams = exact
        }

        internal init(constant: Int, exactParams: [LeanExactName: Int]) {
            self.constant = constant
            self.exactParams = exactParams
        }

        /// Whether `self` is guaranteed `>= 1` for all parameter assignments.
        public var isNonZero: Bool {
            if constant > 0 { return true }
            for offset in exactParams.values where offset > 0 { return true }
            return false
        }

        public var isZero: Bool {
            constant == 0 && exactParams.isEmpty
        }

        public static func max(_ lhs: NormalLevel, _ rhs: NormalLevel) -> NormalLevel {
            var merged = lhs.exactParams
            for (name, offset) in rhs.exactParams {
                merged[name] = LeanLevel.levelMax(merged[name] ?? 0, offset)
            }
            return NormalLevel(constant: LeanLevel.levelMax(lhs.constant, rhs.constant), exactParams: merged)
        }

        func isLeq(_ other: NormalLevel) -> Bool {
            if constant > other.constant { return false }
            for (p, offA) in exactParams {
                guard let offB = other.exactParams[p], offA <= offB else { return false }
            }
            return true
        }
    }

    enum LevelSplitMode: Equatable {
        case zero
        case positive
    }

    /// Evaluates `levelID` under partial zero/positive assignments for `imax` RHS parameters,
    /// or returns the first unresolved parameter appearing on the RHS of a live `imax` (RT3-LK2).
    func evalLevelWithSplits(
        _ levelID: Int,
        splits: [LeanExactName: LevelSplitMode],
        budget: inout Budget
    ) throws(LeanError) -> (normal: NormalLevel?, splitParam: LeanExactName?) {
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
                            let exact = LeanExactName(name)
                            switch splits[exact] {
                                case .zero: results.append(NormalLevel(constant: 0))
                                case .positive: results.append(NormalLevel(constant: 1, exactParams: [exact: 1]))
                                case nil: results.append(NormalLevel(constant: 0, exactParams: [exact: 0]))
                            }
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
                    guard let top = results.popLast() else {
                        throw .invalidIndex(kind: "level-stack", index: 0)
                    }
                    results.append(try incrementLevel(top))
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
                    } else if lhs.exactParams.isEmpty && lhs.constant <= 1 {
                        results.append(rhs)
                    } else if lhs == rhs {
                        results.append(lhs)
                    } else if let splitParam = rhs.exactParams.keys
                        .sorted(by: { $0.raw.utf8.lexicographicallyPrecedes($1.raw.utf8) })
                        .first(where: { splits[$0] == nil })
                    {
                        // RT3-LK2: never collapse `imax lhs rhs` to `max lhs rhs` without case-splitting!
                        return (nil, splitParam)
                    } else {
                        results.append(NormalLevel.max(lhs, rhs))
                    }
            }
        }
        guard let final = results.last else {
            throw .invalidIndex(kind: "level", index: levelID)
        }
        return (final, nil)
    }

    private func incrementLevel(_ level: NormalLevel) throws(LeanError) -> NormalLevel {
        guard level.constant < Int.max else {
            throw .limit(LimitError(kind: .depth, limit: Int.max, operation: "LeanEnvironment.normalizeLevel"))
        }
        var out = level
        out.constant = LeanLevel.levelSucc(out.constant)
        for key in out.exactParams.keys {
            if let cur = out.exactParams[key], cur < Int.max {
                out.exactParams[key] = LeanLevel.levelSucc(cur)
            }
        }
        return out
    }

    /// Evaluates a universe level into its normalized representation.
    public func normalizeLevel(_ levelID: Int, budget: inout Budget) throws(LeanError) -> NormalLevel {
        let res = try evalLevelWithSplits(levelID, splits: [:], budget: &budget)
        if let normal = res.normal { return normal }
        var splits: [LeanExactName: LevelSplitMode] = [:]
        var cur = res
        while let param = cur.splitParam {
            splits[param] = .positive
            cur = try evalLevelWithSplits(levelID, splits: splits, budget: &budget)
        }
        return cur.normal ?? NormalLevel(constant: 0)
    }

    /// Exact sound universe ordering `lhs <= rhs` across ALL parameter assignments,
    /// using Lean 4's case-split on parameters occurring on the RHS of `imax` (RT2-LK2, RT3-LK2).
    public func isLevelLeq(_ lhs: Int, _ rhs: Int, budget: inout Budget) throws(LeanError) -> Bool {
        if lhs == rhs { return true }
        var work: [[LeanExactName: LevelSplitMode]] = [[:]]
        var branchCount = 0
        while let splits = work.popLast() {
            branchCount += 1
            if branchCount > 512 { return false }
            let evalA = try evalLevelWithSplits(lhs, splits: splits, budget: &budget)
            if let param = evalA.splitParam {
                var z = splits
                z[param] = .zero
                var p = splits
                p[param] = .positive
                work.append(p)
                work.append(z)
                continue
            }
            let evalB = try evalLevelWithSplits(rhs, splits: splits, budget: &budget)
            if let param = evalB.splitParam {
                var z = splits
                z[param] = .zero
                var p = splits
                p[param] = .positive
                work.append(p)
                work.append(z)
                continue
            }
            guard let normA = evalA.normal, let normB = evalB.normal, normA.isLeq(normB) else {
                return false
            }
        }
        return true
    }

    /// Exact sound universe equivalence `lhs == rhs` across ALL parameter assignments (RT3-LK2).
    public func isLevelEquiv(_ lhs: Int, _ rhs: Int, budget: inout Budget) throws(LeanError) -> Bool {
        if lhs == rhs { return true }
        let ab = try isLevelLeq(lhs, rhs, budget: &budget)
        if !ab { return false }
        return try isLevelLeq(rhs, lhs, budget: &budget)
    }

    /// Returns `true` iff `levelID` is guaranteed strictly positive (`>= 1`, never `Prop`) under
    /// ALL universe parameter assignments (RT3-LK1).
    public func isLevelNonZero(_ levelID: Int, budget: inout Budget) throws(LeanError) -> Bool {
        var work: [[LeanExactName: LevelSplitMode]] = [[:]]
        var branchCount = 0
        while let splits = work.popLast() {
            branchCount += 1
            if branchCount > 512 { return false }
            let eval = try evalLevelWithSplits(levelID, splits: splits, budget: &budget)
            if let param = eval.splitParam {
                var z = splits
                z[param] = .zero
                var p = splits
                p[param] = .positive
                work.append(p)
                work.append(z)
                continue
            }
            guard let norm = eval.normal, norm.isNonZero else { return false }
        }
        return true
    }
}
