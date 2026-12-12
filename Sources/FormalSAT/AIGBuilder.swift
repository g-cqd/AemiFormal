public import FormalSupport

/// And-Inverter Graph (AIG) builder with structural hashing and constant folding that emits
/// compact Tseitin CNF directly into a ``CDCLSolver``.
public struct AIGBuilder: Sendable {
    public var solver: CDCLSolver
    /// Canonical constant `true` literal (variable 0, forced true at level 0).
    public let trueLit: SATLiteral
    /// Canonical constant `false` literal (`trueLit.negated`).
    public let falseLit: SATLiteral
    private var andCache: [UInt64: SATLiteral] = [:]
    private var xorCache: [UInt64: SATLiteral] = [:]

    public init(recordProof: Bool = false) {
        var s = CDCLSolver(recordProof: recordProof)
        let v0 = s.newVariable()
        let tLit = SATLiteral(variable: v0, isNegated: false)
        _ = s.addClause([tLit])
        self.solver = s
        self.trueLit = tLit
        self.falseLit = tLit.negated
    }

    public mutating func freshLiteral(budget: inout Budget) throws(SATError) -> SATLiteral {
        do { try budget.checkNodes(solver.variableCount + 1, operation: "AIGBuilder.freshLiteral") } catch {
            throw .limit(error)
        }
        return SATLiteral(variable: solver.newVariable(), isNegated: false)
    }

    public mutating func assertTrue(_ lit: SATLiteral) {
        _ = solver.addClause([lit])
    }

    @inline(__always)
    public func not(_ a: SATLiteral) -> SATLiteral {
        a.negated
    }

    public mutating func and(_ a: SATLiteral, _ b: SATLiteral, budget: inout Budget) throws(SATError) -> SATLiteral {
        if a == falseLit || b == falseLit || a == b.negated { return falseLit }
        if a == trueLit { return b }
        if b == trueLit || a == b { return a }
        let lo = min(a.raw, b.raw)
        let hi = max(a.raw, b.raw)
        let key = (UInt64(lo) << 32) | UInt64(hi)
        if let existing = andCache[key] { return existing }
        let out = try freshLiteral(budget: &budget)
        // out <=> (a /\ b)
        _ = solver.addClause([out.negated, a])
        _ = solver.addClause([out.negated, b])
        _ = solver.addClause([out, a.negated, b.negated])
        andCache[key] = out
        return out
    }

    public mutating func or(_ a: SATLiteral, _ b: SATLiteral, budget: inout Budget) throws(SATError) -> SATLiteral {
        try and(a.negated, b.negated, budget: &budget).negated
    }

    public mutating func implies(_ a: SATLiteral, _ b: SATLiteral, budget: inout Budget) throws(SATError) -> SATLiteral
    {
        try or(a.negated, b, budget: &budget)
    }

    public mutating func xor(_ a: SATLiteral, _ b: SATLiteral, budget: inout Budget) throws(SATError) -> SATLiteral {
        if a == falseLit { return b }
        if b == falseLit { return a }
        if a == trueLit { return b.negated }
        if b == trueLit { return a.negated }
        if a == b { return falseLit }
        if a == b.negated { return trueLit }
        // Normalize polarities: (~a XOR b) == ~(a XOR b), (~a XOR ~b) == (a XOR b)
        let flip = a.isNegated != b.isNegated
        let ua = SATLiteral(variable: a.variable, isNegated: false)
        let ub = SATLiteral(variable: b.variable, isNegated: false)
        let lo = min(ua.raw, ub.raw)
        let hi = max(ua.raw, ub.raw)
        let key = (UInt64(lo) << 32) | UInt64(hi)
        if let existing = xorCache[key] {
            return flip ? existing.negated : existing
        }
        let out = try freshLiteral(budget: &budget)
        // 4 compact Tseitin clauses for out <=> (ua XOR ub)
        _ = solver.addClause([out.negated, ua, ub])
        _ = solver.addClause([out.negated, ua.negated, ub.negated])
        _ = solver.addClause([out, ua.negated, ub])
        _ = solver.addClause([out, ua, ub.negated])
        xorCache[key] = out
        return flip ? out.negated : out
    }

    public mutating func iff(_ a: SATLiteral, _ b: SATLiteral, budget: inout Budget) throws(SATError) -> SATLiteral {
        try xor(a, b, budget: &budget).negated
    }

    public mutating func ite(
        _ cond: SATLiteral,
        _ thenLit: SATLiteral,
        _ elseLit: SATLiteral,
        budget: inout Budget
    ) throws(SATError) -> SATLiteral {
        if cond == trueLit { return thenLit }
        if cond == falseLit { return elseLit }
        if thenLit == elseLit { return thenLit }
        if thenLit == trueLit { return try or(cond, elseLit, budget: &budget) }
        if thenLit == falseLit { return try and(cond.negated, elseLit, budget: &budget) }
        if elseLit == trueLit { return try or(cond.negated, thenLit, budget: &budget) }
        if elseLit == falseLit { return try and(cond, thenLit, budget: &budget) }
        let out = try freshLiteral(budget: &budget)
        // out <=> (cond ? thenLit : elseLit) with consensus clauses for stronger BCP
        _ = solver.addClause([cond.negated, thenLit.negated, out])
        _ = solver.addClause([cond.negated, thenLit, out.negated])
        _ = solver.addClause([cond, elseLit.negated, out])
        _ = solver.addClause([cond, elseLit, out.negated])
        _ = solver.addClause([thenLit.negated, elseLit.negated, out])
        _ = solver.addClause([thenLit, elseLit, out.negated])
        return out
    }

    public mutating func andAll(_ lits: [SATLiteral], budget: inout Budget) throws(SATError) -> SATLiteral {
        var acc = trueLit
        for l in lits {
            acc = try and(acc, l, budget: &budget)
            if acc == falseLit { return falseLit }
        }
        return acc
    }

    public mutating func orAll(_ lits: [SATLiteral], budget: inout Budget) throws(SATError) -> SATLiteral {
        var acc = falseLit
        for l in lits {
            acc = try or(acc, l, budget: &budget)
            if acc == trueLit { return trueLit }
        }
        return acc
    }
}
