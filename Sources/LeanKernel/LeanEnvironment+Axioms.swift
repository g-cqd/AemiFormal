public import FormalSupport

extension LeanEnvironment {
    /// Reusable scratch storage for `collectAxioms`, eliminating 5 collection allocations per declaration.
    public struct AxiomScratch: Sendable {
        var visitedDecls: Set<LeanExactName> = []
        var visitedExprs: Set<Int> = []
        var declStack: [String] = []
        var exprStack: [Int] = []
        var axioms: Set<String> = []

        public init() {}

        mutating func reset() {
            visitedDecls.removeAll(keepingCapacity: true)
            visitedExprs.removeAll(keepingCapacity: true)
            declStack.removeAll(keepingCapacity: true)
            exprStack.removeAll(keepingCapacity: true)
            axioms.removeAll(keepingCapacity: true)
        }
    }

    /// Iteratively computes every axiom transitively referenced by `declarationName`, reusing
    /// `cache` and `scratch` for `O(N)` zero-churn checking across large declaration graphs.
    public func collectAxioms(
        of declarationName: String,
        cache: inout [String: [String]],
        scratch: inout AxiomScratch,
        budget: inout Budget
    ) throws(LeanError) -> [String] {
        if let cached = cache[declarationName] { return cached }
        guard declaration(declarationName) != nil else { throw .unknownConstant(declarationName) }
        scratch.reset()
        scratch.declStack.append(declarationName)

        while !scratch.declStack.isEmpty || !scratch.exprStack.isEmpty {
            do { try budget.consumeSteps(operation: "LeanEnvironment.collectAxioms") } catch { throw .limit(error) }
            if let exprID = scratch.exprStack.popLast() {
                if !scratch.visitedExprs.insert(exprID).inserted { continue }
                try collectExprDeps(exprID, cache: cache, scratch: &scratch)
            } else if let name = scratch.declStack.popLast() {
                if let known = cache[name] {
                    if !known.isEmpty { scratch.axioms.formUnion(known) }
                    continue
                }
                if !scratch.visitedDecls.insert(LeanExactName(name)).inserted { continue }
                guard let decl = declaration(name) else { throw .unknownConstant(name) }
                if case .axiom(let axName, _, _) = decl { scratch.axioms.insert(axName) }
                scratch.exprStack.append(decl.type)
                if let value = decl.value { scratch.exprStack.append(value) }
            }
        }
        let sorted = scratch.axioms.isEmpty ? [] : scratch.axioms.sorted()
        cache[declarationName] = sorted
        return sorted
    }

    private func collectExprDeps(
        _ exprID: Int,
        cache: [String: [String]],
        scratch: inout AxiomScratch
    ) throws(LeanError) {
        switch try expr(exprID) {
            case .const(let name, _):
                if let known = cache[name] {
                    if !known.isEmpty { scratch.axioms.formUnion(known) }
                } else if !scratch.visitedDecls.contains(LeanExactName(name)) {
                    scratch.declStack.append(name)
                }
            case .app(let fn, let arg):
                scratch.exprStack.append(fn)
                scratch.exprStack.append(arg)
            case .lam(_, let domain, let body, _), .forallE(_, let domain, let body, _):
                scratch.exprStack.append(domain)
                scratch.exprStack.append(body)
            case .letE(_, let type, let value, let body):
                scratch.exprStack.append(type)
                scratch.exprStack.append(value)
                scratch.exprStack.append(body)
            case .proj(_, _, let structExpr):
                scratch.exprStack.append(structExpr)
            case .fvar(_, _, let type):
                scratch.exprStack.append(type)
            case .litNat:
                for dep in ["Nat", "Nat.zero", "Nat.succ"] {
                    if let known = cache[dep] {
                        if !known.isEmpty { scratch.axioms.formUnion(known) }
                    } else if declaration(dep) != nil && !scratch.visitedDecls.contains(LeanExactName(dep)) {
                        scratch.declStack.append(dep)
                    }
                }
            case .litStr:
                // Report #19 §2 (`s1-False-via-literal-hiding-axiom-Char.ofNat`): string literals
                // expand to `String.mk (List.cons (Char.ofNat ...) ... List.nil)`, so any axiom
                // in those declarations (e.g., `axiom Char.ofNat : Nat → Char`) MUST be reported!
                for dep in ["String", "String.mk", "List", "List.nil", "List.cons", "Char", "Char.ofNat", "Nat"] {
                    if let known = cache[dep] {
                        if !known.isEmpty { scratch.axioms.formUnion(known) }
                    } else if declaration(dep) != nil && !scratch.visitedDecls.contains(LeanExactName(dep)) {
                        scratch.declStack.append(dep)
                    }
                }
            case .bvar, .sort:
                break
        }
    }

    /// Iteratively computes every axiom transitively referenced by `declarationName`.
    public func collectAxioms(of declarationName: String, budget: inout Budget) throws(LeanError) -> [String] {
        var emptyCache: [String: [String]] = [:]
        var scratch = AxiomScratch()
        return try collectAxioms(of: declarationName, cache: &emptyCache, scratch: &scratch, budget: &budget)
    }
}
