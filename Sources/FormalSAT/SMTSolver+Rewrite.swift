internal import FormalSupport

extension SMTSolver {
    struct RewriteArena {
        var terms: [SMTTerm] = []
        var index: [SMTTerm: Int] = [:]

        mutating func intern(_ term: SMTTerm) -> Int {
            if let existing = index[term] { return existing }
            let id = terms.count
            terms.append(term)
            index[term] = id
            return id
        }
    }

    private enum RewriteFrame {
        case visit(Int)
        case finishApply(origID: Int, op: String, indices: [Int], args: [Int])
        case finishLet(origID: Int, bindings: [(String, Int)], body: Int)
    }

    /// Strictly iterative bottom-up word-level algebraic simplifier & AC canonicalizer (ADR-0003).
    /// Performs constant folding, identity/absorbing laws, AC flattening & canonical sorting for
    /// `bvadd`/`bvmul`/`bvand`/`bvor`/`bvxor`/`and`/`or`/`=`, and McCarthy array read-over-write.
    static func simplifyAssertions(
        terms: [SMTTerm],
        assertions: [Int],
        budget: inout Budget
    ) throws(SATError) -> (terms: [SMTTerm], assertions: [Int], triviallyUnsat: Bool) {
        var arena = RewriteArena()
        arena.terms.reserveCapacity(terms.count)
        var memo = [Int](repeating: -1, count: terms.count)
        var stack: [RewriteFrame] = []
        stack.reserveCapacity(64)

        var newAssertions: [Int] = []
        newAssertions.reserveCapacity(assertions.count)

        for root in assertions {
            let simplified = try rewriteTerm(
                root,
                src: terms,
                memo: &memo,
                arena: &arena,
                stack: &stack,
                budget: &budget
            )
            if case .boolLit(false) = arena.terms[simplified] {
                return (arena.terms, [simplified], true)
            }
            if case .boolLit(true) = arena.terms[simplified] {
                continue
            }
            newAssertions.append(simplified)
        }
        return (arena.terms, newAssertions, false)
    }

    // swiftlint:disable:next function_parameter_count
    private static func rewriteTerm(
        _ rootID: Int,
        src: [SMTTerm],
        memo: inout [Int],
        arena: inout RewriteArena,
        stack: inout [RewriteFrame],
        budget: inout Budget
    ) throws(SATError) -> Int {
        if rootID >= 0, rootID < memo.count, memo[rootID] >= 0 { return memo[rootID] }
        stack.removeAll(keepingCapacity: true)
        stack.append(.visit(rootID))

        while let frame = stack.popLast() {
            do { try budget.consumeSteps(operation: "SMTSolver.rewrite") } catch { throw .limit(error) }
            switch frame {
                case .visit(let id):
                    guard id >= 0, id < src.count else { throw .typeError("invalid term id \(id)") }
                    if memo[id] >= 0 { continue }
                    switch src[id] {
                        case .boolLit, .bvLit, .symbol:
                            memo[id] = arena.intern(src[id])
                        case .apply(let op, let indices, let args):
                            stack.append(.finishApply(origID: id, op: op, indices: indices, args: args))
                            for a in args.reversed() where memo[a] < 0 {
                                stack.append(.visit(a))
                            }
                        case .letExpr(let bindings, let body):
                            stack.append(.finishLet(origID: id, bindings: bindings, body: body))
                            if memo[body] < 0 { stack.append(.visit(body)) }
                            for (_, rhs) in bindings.reversed() where memo[rhs] < 0 {
                                stack.append(.visit(rhs))
                            }
                    }
                case .finishApply(let origID, let op, let indices, let origArgs):
                    var newArgs: [Int] = []
                    newArgs.reserveCapacity(origArgs.count)
                    for a in origArgs { newArgs.append(memo[a]) }
                    memo[origID] = simplifyApply(op: op, indices: indices, args: newArgs, arena: &arena)
                case .finishLet(let origID, let origBindings, let origBody):
                    var newBindings: [(String, Int)] = []
                    newBindings.reserveCapacity(origBindings.count)
                    for (n, rhs) in origBindings { newBindings.append((n, memo[rhs])) }
                    memo[origID] = arena.intern(.letExpr(bindings: newBindings, body: memo[origBody]))
            }
        }
        return memo[rootID]
    }

    // swiftlint:disable:next cyclomatic_complexity
    private static func simplifyApply(
        op: String,
        indices: [Int],
        args: [Int],
        arena: inout RewriteArena
    ) -> Int {
        switch op {
            case "not":
                if args.count == 1 { return simplifyNot(args[0], arena: &arena) }
            case "and":
                return simplifyBoolAC(isAnd: true, args: args, arena: &arena)
            case "or":
                return simplifyBoolAC(isAnd: false, args: args, arena: &arena)
            case "=>":
                if args.count == 2 {
                    if args[0] == args[1] { return arena.intern(.boolLit(true)) }
                    if case .boolLit(false) = arena.terms[args[0]] { return arena.intern(.boolLit(true)) }
                    if case .boolLit(true) = arena.terms[args[0]] { return args[1] }
                    if case .boolLit(true) = arena.terms[args[1]] { return arena.intern(.boolLit(true)) }
                    if case .boolLit(false) = arena.terms[args[1]] { return simplifyNot(args[0], arena: &arena) }
                }
            case "xor":
                if args.count == 2 {
                    if args[0] == args[1] { return arena.intern(.boolLit(false)) }
                    if case .boolLit(let a) = arena.terms[args[0]], case .boolLit(let b) = arena.terms[args[1]] {
                        return arena.intern(.boolLit(a != b))
                    }
                }
            case "ite":
                if args.count == 3 {
                    if case .boolLit(let c) = arena.terms[args[0]] { return c ? args[1] : args[2] }
                    if args[1] == args[2] { return args[1] }
                    if case .boolLit(true) = arena.terms[args[1]], case .boolLit(false) = arena.terms[args[2]] {
                        return args[0]
                    }
                    if case .boolLit(false) = arena.terms[args[1]], case .boolLit(true) = arena.terms[args[2]] {
                        return simplifyNot(args[0], arena: &arena)
                    }
                }
            case "=":
                if args.count == 2 {
                    if args[0] == args[1] { return arena.intern(.boolLit(true)) }
                    if let eqLit = compareEqualLiterals(arena.terms[args[0]], arena.terms[args[1]]) {
                        return arena.intern(.boolLit(eqLit))
                    }
                    let lo = min(args[0], args[1])
                    let hi = max(args[0], args[1])
                    return arena.intern(.apply(op: "=", indices: indices, args: [lo, hi]))
                }
            case "distinct":
                if args.count == 2 {
                    if args[0] == args[1] { return arena.intern(.boolLit(false)) }
                    if let eqLit = compareEqualLiterals(arena.terms[args[0]], arena.terms[args[1]]) {
                        return arena.intern(.boolLit(!eqLit))
                    }
                }
            case "select":
                if args.count == 2 {
                    return simplifySelect(arrayID: args[0], indexID: args[1], arena: &arena)
                }
            case "bvadd", "bvmul", "bvsub", "bvneg", "bvnot", "bvand", "bvor", "bvxor",
                "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge":
                if let rewritten = simplifyBVApply(op: op, args: args, arena: &arena) {
                    return rewritten
                }
            default:
                break
        }
        return arena.intern(.apply(op: op, indices: indices, args: args))
    }

    private static func simplifyNot(_ id: Int, arena: inout RewriteArena) -> Int {
        switch arena.terms[id] {
            case .boolLit(let b): return arena.intern(.boolLit(!b))
            case .apply("not", _, let inner) where inner.count == 1: return inner[0]
            case .apply("=>", _, let inner) where inner.count == 2:
                // `(not (=> A B))` is identically `(and A (not B))`, exposing all antecedent bounds!
                let notB = simplifyNot(inner[1], arena: &arena)
                return simplifyBoolAC(isAnd: true, args: [inner[0], notB], arena: &arena)
            default: return arena.intern(.apply(op: "not", indices: [], args: [id]))
        }
    }

    /// Iterative McCarthy array read-over-write simplification (ADR-0003: zero recursion).
    private static func simplifySelect(arrayID: Int, indexID: Int, arena: inout RewriteArena) -> Int {
        var curArray = arrayID
        while case .apply("store", _, let sArgs) = arena.terms[curArray], sArgs.count == 3 {
            if sArgs[1] == indexID { return sArgs[2] }
            if let eq = compareEqualLiterals(arena.terms[sArgs[1]], arena.terms[indexID]), !eq {
                curArray = sArgs[0]
                continue
            }
            break
        }
        return arena.intern(.apply(op: "select", indices: [], args: [curArray, indexID]))
    }

    private static func simplifyBoolAC(isAnd: Bool, args: [Int], arena: inout RewriteArena) -> Int {
        let op = isAnd ? "and" : "or"
        let identity = isAnd
        let absorbing = !isAnd
        var flat: [Int] = []
        var stack: [Int] = Array(args.reversed())
        while let cur = stack.popLast() {
            if case .boolLit(let b) = arena.terms[cur] {
                if b == absorbing { return arena.intern(.boolLit(absorbing)) }
                continue
            }
            if case .apply(op, _, let sub) = arena.terms[cur] {
                for s in sub.reversed() { stack.append(s) }
            } else {
                flat.append(cur)
            }
        }
        if flat.isEmpty { return arena.intern(.boolLit(identity)) }
        flat.sort()
        var unique: [Int] = []
        unique.reserveCapacity(flat.count)
        for id in flat where unique.last != id { unique.append(id) }
        if unique.count == 1 { return unique[0] }
        let idSet = Set(unique)
        for id in unique {
            if case .apply("not", _, let inner) = arena.terms[id], inner.count == 1, idSet.contains(inner[0]) {
                return arena.intern(.boolLit(absorbing))
            }
        }
        return arena.intern(.apply(op: op, indices: [], args: unique))
    }

    private static func compareEqualLiterals(_ lhs: SMTTerm, _ rhs: SMTTerm) -> Bool? {
        switch (lhs, rhs) {
            case (.boolLit(let a), .boolLit(let b)): return a == b
            case (.bvLit(let a), .bvLit(let b)): return a == b
            default: return nil
        }
    }
}
