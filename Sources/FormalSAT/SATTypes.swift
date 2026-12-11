/// Compact packed propositional literal (`raw = (variable << 1) | (isNegated ? 1 : 0)`).
public struct SATLiteral: Hashable, Sendable, Comparable {
    public let raw: UInt32

    @inlinable
    public init(raw: UInt32) {
        self.raw = raw
    }

    @inlinable
    public init(variable: Int, isNegated: Bool = false) {
        self.raw = (UInt32(variable) << 1) | (isNegated ? 1 : 0)
    }

    @inlinable public var variable: Int { Int(raw >> 1) }
    @inlinable public var isNegated: Bool { (raw & 1) != 0 }
    @inlinable public var negated: SATLiteral { SATLiteral(raw: raw ^ 1) }
    @inlinable public var index: Int { Int(raw) }

    @inlinable
    public static func < (lhs: SATLiteral, rhs: SATLiteral) -> Bool {
        lhs.raw < rhs.raw
    }
}

/// Result of solving a propositional CNF formula.
public enum SATResult: Equatable, Sendable {
    /// Satisfiable with a total Boolean model indexed by variable id (`0 ..< variableCount`).
    case sat(model: [Bool])
    /// Unsatisfiable, optionally accompanied by a Reverse Unit Propagation (RUP) proof trace.
    case unsat(rupProof: [[SATLiteral]])
}

/// Independent Reverse Unit Propagation (RUP) checker verifying UNSAT certificates produced by ``CDCLSolver``.
public enum RUPChecker {
    /// Verifies that `proof` derives the empty clause from `originalClauses` purely via RUP steps.
    public static func verify(originalClauses: [[SATLiteral]], proof: [[SATLiteral]]) -> Bool {
        var clauses = originalClauses
        var maxVar = 0
        for c in originalClauses {
            for l in c where l.variable > maxVar { maxVar = l.variable }
        }
        for c in proof {
            for l in c where l.variable > maxVar { maxVar = l.variable }
        }
        var vals = [Int8](repeating: 0, count: maxVar + 1)
        for step in proof {
            if !isRUP(clause: step, given: clauses, vals: &vals) { return false }
            clauses.append(step)
            if step.isEmpty { return true }
        }
        return false
    }

    private static func isRUP(clause: [SATLiteral], given: [[SATLiteral]], vals: inout [Int8]) -> Bool {
        for i in 0 ..< vals.count { vals[i] = 0 }
        var conflict = false
        for lit in clause {
            let v = lit.variable
            let need: Int8 = lit.isNegated ? 1 : -1  // falsify `lit`
            if vals[v] == -need { return true }  // tautological clause
            vals[v] = need
        }
        var changed = true
        while changed && !conflict {
            changed = false
            for c in given {
                var sat = false
                var unassignedCount = 0
                var lastUnassigned = SATLiteral(raw: 0)
                for lit in c {
                    let val = vals[lit.variable]
                    if val == 0 {
                        unassignedCount += 1
                        lastUnassigned = lit
                    } else if (val == 1 && !lit.isNegated) || (val == -1 && lit.isNegated) {
                        sat = true
                        break
                    }
                }
                if sat { continue }
                if unassignedCount == 0 {
                    conflict = true
                    break
                }
                if unassignedCount == 1 {
                    vals[lastUnassigned.variable] = lastUnassigned.isNegated ? -1 : 1
                    changed = true
                }
            }
        }
        return conflict
    }
}
