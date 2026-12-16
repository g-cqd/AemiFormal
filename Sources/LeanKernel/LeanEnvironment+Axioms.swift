internal import FormalSupport

extension LeanEnvironment {
    struct AxiomScratch {
        var visitedDecls: Set<LeanExactName> = []
        var visitedExprs: Set<Int> = []
        var declStack: [String] = []
        var exprStack: [Int] = []
        var axioms: Set<LeanExactName> = []

        mutating func reset() {
            visitedDecls.removeAll(keepingCapacity: true)
            visitedExprs.removeAll(keepingCapacity: true)
            declStack.removeAll(keepingCapacity: true)
            exprStack.removeAll(keepingCapacity: true)
            axioms.removeAll(keepingCapacity: true)
        }
    }

    /// Collects all axioms transitively referenced by `declarationName`, reusing `cache` for O(N) chains.
    func collectAxioms(
        of declarationName: String,
        cache: inout [LeanExactName: [String]],
        scratch: inout AxiomScratch,
        budget: inout Budget
    ) throws(LeanError) -> [String] {
        let exactDecl = LeanExactName(declarationName)
        if let cached = cache[exactDecl] { return cached }
        guard declaration(declarationName) != nil else { throw .unknownConstant(declarationName) }
        scratch.reset()
        scratch.declStack.append(declarationName)

        while !scratch.declStack.isEmpty || !scratch.exprStack.isEmpty {
            do { try budget.consumeSteps(operation: "LeanEnvironment.collectAxioms") } catch { throw .limit(error) }
            if let exprID = scratch.exprStack.popLast() {
                if !scratch.visitedExprs.insert(exprID).inserted { continue }
                try collectExprDeps(exprID, cache: cache, scratch: &scratch)
            } else if let name = scratch.declStack.popLast() {
                let exact = LeanExactName(name)
                if let known = cache[exact] {
                    for ax in known { scratch.axioms.insert(LeanExactName(ax)) }
                    continue
                }
                if !scratch.visitedDecls.insert(exact).inserted { continue }
                guard let decl = declaration(name) else { throw .unknownConstant(name) }
                if case .axiom(let axName, _, _) = decl { scratch.axioms.insert(LeanExactName(axName)) }
                scratch.exprStack.append(decl.type)
                if let value = decl.value { scratch.exprStack.append(value) }
            }
        }
        let sorted = scratch.axioms.isEmpty ? [] : scratch.axioms.map(\.raw).sorted()
        cache[exactDecl] = sorted
        return sorted
    }

    private func collectExprDeps(
        _ exprID: Int,
        cache: [LeanExactName: [String]],
        scratch: inout AxiomScratch
    ) throws(LeanError) {
        switch try expr(exprID) {
            case .const(let name, _):
                let exact = LeanExactName(name)
                if let known = cache[exact] {
                    for ax in known { scratch.axioms.insert(LeanExactName(ax)) }
                } else if !scratch.visitedDecls.contains(exact) {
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
                    let exact = LeanExactName(dep)
                    if let known = cache[exact] {
                        for ax in known { scratch.axioms.insert(LeanExactName(ax)) }
                    } else if declaration(dep) != nil && !scratch.visitedDecls.contains(exact) {
                        scratch.declStack.append(dep)
                    }
                }
            case .litStr:
                for dep in ["String", "String.mk", "List", "List.nil", "List.cons", "Char", "Char.ofNat", "Nat"] {
                    let exact = LeanExactName(dep)
                    if let known = cache[exact] {
                        for ax in known { scratch.axioms.insert(LeanExactName(ax)) }
                    } else if declaration(dep) != nil && !scratch.visitedDecls.contains(exact) {
                        scratch.declStack.append(dep)
                    }
                }
            case .bvar, .sort:
                break
        }
    }
}
