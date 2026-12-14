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
        case finishConstArray(origID: Int, index: SMTSort.ScalarSort, element: SMTSort.ScalarSort, value: Int)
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
                        case .constArray(let idx, let elem, let val):
                            stack.append(.finishConstArray(origID: id, index: idx, element: elem, value: val))
                            if memo[val] < 0 { stack.append(.visit(val)) }
                        case .letExpr(let bindings, let body):
                            stack.append(.finishLet(origID: id, bindings: bindings, body: body))
                            if memo[body] < 0 { stack.append(.visit(body)) }
                            for (_, rhs) in bindings.reversed() where memo[rhs] < 0 {
                                stack.append(.visit(rhs))
                            }
                    }
                case .finishConstArray(let origID, let idx, let elem, let origVal):
                    memo[origID] = arena.intern(.constArray(index: idx, element: elem, value: memo[origVal]))
                case .finishApply(let origID, let op, let indices, let origArgs):
                    var newArgs: [Int] = []
                    newArgs.reserveCapacity(origArgs.count)
                    for a in origArgs { newArgs.append(memo[a]) }
                    memo[origID] = try simplifyApply(
                        op: op,
                        indices: indices,
                        args: newArgs,
                        arena: &arena,
                        budget: &budget
                    )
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
        arena: inout RewriteArena,
        budget: inout Budget
    ) throws(SATError) -> Int {
        switch op {
            case "not":
                if args.count == 1 { return try simplifyNot(args[0], arena: &arena, budget: &budget) }
            case "and":
                if args.count >= 2 {
                    return try simplifyBoolAC(isAnd: true, args: args, arena: &arena, budget: &budget)
                }
            case "or":
                if args.count >= 2 {
                    return try simplifyBoolAC(isAnd: false, args: args, arena: &arena, budget: &budget)
                }
            case "=>":
                if args.count == 2 {
                    if args[0] == args[1] { return arena.intern(.boolLit(true)) }
                    if case .boolLit(false) = arena.terms[args[0]] { return arena.intern(.boolLit(true)) }
                    if case .boolLit(true) = arena.terms[args[0]] { return args[1] }
                    if case .boolLit(true) = arena.terms[args[1]] { return arena.intern(.boolLit(true)) }
                    if case .boolLit(false) = arena.terms[args[1]] {
                        return try simplifyNot(args[0], arena: &arena, budget: &budget)
                    }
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
                        return try simplifyNot(args[0], arena: &arena, budget: &budget)
                    }
                }
            case "=":
                if args.count == 2 {
                    if args[0] == args[1] { return arena.intern(.boolLit(true)) }
                    if let eqLit = arena.terms[args[0]].equalLiteral(arena.terms[args[1]]) {
                        return arena.intern(.boolLit(eqLit))
                    }
                    let lo = min(args[0], args[1])
                    let hi = max(args[0], args[1])
                    return arena.intern(.apply(op: "=", indices: indices, args: [lo, hi]))
                }
            case "distinct":
                if args.count == 2 {
                    if args[0] == args[1] { return arena.intern(.boolLit(false)) }
                    if let eqLit = arena.terms[args[0]].equalLiteral(arena.terms[args[1]]) {
                        return arena.intern(.boolLit(!eqLit))
                    }
                }
            case "select":
                if args.count == 2 {
                    return try simplifySelect(arrayID: args[0], indexID: args[1], arena: &arena, budget: &budget)
                }
            case "bvadd", "bvmul", "bvsub", "bvneg", "bvnot", "bvand", "bvor", "bvxor",
                "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge":
                if let rewritten = try simplifyBVApply(op: op, args: args, arena: &arena, budget: &budget) {
                    return rewritten
                }
            default:
                break
        }
        return arena.intern(.apply(op: op, indices: indices, args: args))
    }
}
