public import FormalSupport

extension LeanEnvironment {
    /// Iteratively substitutes universe parameters in `levelID`.
    public mutating func instantiateLevel(
        _ levelID: Int,
        subst: [String: Int],
        budget: inout Budget
    ) throws(LeanError) -> Int {
        if subst.isEmpty || !hasLevelParam(levelID) { return levelID }
        var exactSubst: [LeanExactName: Int] = [:]
        exactSubst.reserveCapacity(subst.count)
        for (k, v) in subst { exactSubst[LeanExactName(k)] = v }
        return try instantiateLevelExact(levelID, subst: exactSubst, budget: &budget)
    }

    mutating func instantiateLevelExact(
        _ levelID: Int,
        subst exactSubst: [LeanExactName: Int],
        budget: inout Budget
    ) throws(LeanError) -> Int {
        if exactSubst.isEmpty || !hasLevelParam(levelID) { return levelID }
        var memo: [Int: Int] = [:]
        var stack: [(id: Int, expanded: Bool)] = [(levelID, false)]
        while let frame = stack.popLast() {
            if memo[frame.id] != nil { continue }
            if !hasLevelParam(frame.id) {
                memo[frame.id] = frame.id
                continue
            }
            do {
                try budget.consumeSteps(operation: "LeanEnvironment.instantiateLevel")
                try budget.checkDepth(stack.count, operation: "LeanEnvironment.instantiateLevel")
            } catch {
                throw .limit(error)
            }
            let lvl = try level(frame.id)
            switch lvl {
                case .zero:
                    memo[frame.id] = frame.id
                case .param(let name):
                    memo[frame.id] = exactSubst[LeanExactName(name)] ?? frame.id
                case .succ(let inner):
                    if frame.expanded {
                        memo[frame.id] = try internLevel(.succ(memo[inner] ?? inner), budget: &budget)
                    } else {
                        stack.append((frame.id, true))
                        stack.append((inner, false))
                    }
                case .max(let lhs, let rhs):
                    if frame.expanded {
                        memo[frame.id] = try internLevel(
                            .max(memo[lhs] ?? lhs, memo[rhs] ?? rhs),
                            budget: &budget
                        )
                    } else {
                        stack.append((frame.id, true))
                        stack.append((rhs, false))
                        stack.append((lhs, false))
                    }
                case .imax(let lhs, let rhs):
                    if frame.expanded {
                        memo[frame.id] = try internLevel(
                            .imax(memo[lhs] ?? lhs, memo[rhs] ?? rhs),
                            budget: &budget
                        )
                    } else {
                        stack.append((frame.id, true))
                        stack.append((rhs, false))
                        stack.append((lhs, false))
                    }
            }
        }
        return memo[levelID] ?? levelID
    }
}
