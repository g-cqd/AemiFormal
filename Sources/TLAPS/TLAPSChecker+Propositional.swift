internal import FormalSAT
internal import FormalSupport
internal import Symbolic
internal import TLACore

extension TLAPSChecker {
    /// Checks whether `exprID` is a pure propositional tautology when every non-boolean
    /// atomic predicate (arithmetic comparisons, definitions, etc.) is abstracted to a Bool variable.
    static func isPropositionalTautology(
        exprID: Int,
        module: TLAModule,
        budget: inout Budget
    ) throws(TLAPSError) -> Bool {
        var atomMap: [String: String] = [:]
        var decls: [String] = []
        let formula = abstractProp(
            exprID: exprID,
            module: module,
            atomMap: &atomMap,
            decls: &decls
        )
        var script = "(set-logic QF_BV)\n"
        for d in decls { script += "(declare-const \(d) Bool)\n" }
        script += "(assert (not \(formula)))\n(check-sat)\n"
        do {
            let parsed = try SMTLibParser.parse(script, budget: &budget)
            return try SMTSolver.checkModel(script: parsed, budget: &budget).0 == .unsat
        } catch {
            return false
        }
    }

    /// Iteratively translates boolean connectives (`/\`, `\/`, `=>`, `<=>`, `~`, `TRUE`, `FALSE`)
    /// into SMT-LIB2 while abstracting every atomic predicate to a canonical Bool symbol.
    private static func abstractProp(
        exprID: Int,
        module: TLAModule,
        atomMap: inout [String: String],
        decls: inout [String]
    ) -> String {
        enum Frame {
            case visit(Int)
            case buildUnary(String)
            case buildBinary(String)
        }
        var work: [Frame] = [.visit(exprID)]
        var results: [String] = []
        while let frame = work.popLast() {
            switch frame {
                case .buildUnary(let op):
                    let a = results.removeLast()
                    results.append("(\(op) \(a))")
                case .buildBinary(let op):
                    let r = results.removeLast()
                    let l = results.removeLast()
                    results.append("(\(op) \(l) \(r))")
                case .visit(let id):
                    switch module.exprs[id] {
                        case .bool(let b):
                            results.append(b ? "true" : "false")
                        case .unary(.not, let inner):
                            work.append(.buildUnary("not"))
                            work.append(.visit(inner))
                        case .binary(.and, let l, let r):
                            work.append(.buildBinary("and"))
                            work.append(.visit(r))
                            work.append(.visit(l))
                        case .binary(.or, let l, let r):
                            work.append(.buildBinary("or"))
                            work.append(.visit(r))
                            work.append(.visit(l))
                        case .binary(.implies, let l, let r):
                            work.append(.buildBinary("=>"))
                            work.append(.visit(r))
                            work.append(.visit(l))
                        case .binary(.iff, let l, let r):
                            work.append(.buildBinary("="))
                            work.append(.visit(r))
                            work.append(.visit(l))
                        default:
                            let key = canonicalKey(exprID: id, module: module)
                            if let sym = atomMap[key] {
                                results.append(sym)
                            } else {
                                let sym = "p_\(atomMap.count)"
                                atomMap[key] = sym
                                decls.append(sym)
                                results.append(sym)
                            }
                    }
            }
        }
        return results.last ?? "false"
    }

    private static func canonicalKey(exprID: Int, module: TLAModule) -> String {
        var work: [Int] = [exprID]
        var parts: [String] = []
        while let id = work.popLast() {
            switch module.exprs[id] {
                case .bool(let b): parts.append(b ? "T" : "F")
                case .int(let n): parts.append("I(\(n))")
                case .string(let s): parts.append("S(\(s))")
                case .ident(let n): parts.append("V(\(n))")
                case .primed(let n): parts.append("P(\(n))")
                case .unchanged(let vs): parts.append("U(\(vs.joined(separator: ",")))")
                case .unary(let op, let a):
                    parts.append("UN(\(op))")
                    work.append(a)
                case .binary(let op, let l, let r):
                    parts.append("BIN(\(op))")
                    work.append(r)
                    work.append(l)
                case .ifThenElse(let c, let t, let e):
                    parts.append("ITE")
                    work.append(e)
                    work.append(t)
                    work.append(c)
                case .call(let n, let args):
                    parts.append("C(\(n),\(args.count))")
                    for a in args.reversed() { work.append(a) }
                default:
                    parts.append("X(\(id))")
            }
        }
        return parts.joined(separator: ";")
    }

    /// Iteratively collects all state variables (unprimed -> step 0, primed -> step 1) referenced
    /// across `exprIDs`, expanding module definitions.
    static func collectReferencedVariables(
        exprIDs: [Int],
        module: TLAModule
    ) -> (step0: Set<String>, step1: Set<String>) {
        let varSet = Set(module.variables)
        var s0: Set<String> = []
        var s1: Set<String> = []
        var stack: [Int] = exprIDs
        var expandedDefs: Set<String> = []
        while let cur = stack.popLast() {
            switch module.exprs[cur] {
                case .ident(let name):
                    if varSet.contains(name) {
                        s0.insert(name)
                    } else if let def = module.definitions[name], def.parameters.isEmpty,
                        expandedDefs.insert(name).inserted
                    {
                        stack.append(def.body)
                    }
                case .primed(let name):
                    if varSet.contains(name) { s1.insert(name) }
                case .unchanged(let names):
                    for name in names where varSet.contains(name) {
                        s0.insert(name)
                        s1.insert(name)
                    }
                case .unary(_, let a), .fieldAccess(let a, _), .boxAction(let a, _):
                    stack.append(a)
                case .binary(_, let l, let r), .funcSet(let l, let r), .funcApply(let l, let r),
                    .letIn(_, let l, let r), .setFilter(_, let l, let r), .funcLiteral(_, let l, let r),
                    .exists(_, let l, let r), .forall(_, let l, let r), .choose(_, let l, let r):
                    stack.append(l)
                    stack.append(r)
                case .ifThenElse(let a, let b, let c), .funcExcept(let a, let b, let c):
                    stack.append(a)
                    stack.append(b)
                    stack.append(c)
                case .caseExpr(let arms):
                    for arm in arms {
                        if let c = arm.condition { stack.append(c) }
                        stack.append(arm.body)
                    }
                case .setLiteral(let xs), .tupleLiteral(let xs):
                    stack.append(contentsOf: xs)
                case .recordLiteral(let fields):
                    for f in fields { stack.append(f.expr) }
                case .call(let name, let args):
                    stack.append(contentsOf: args)
                    if let def = module.definitions[name], expandedDefs.insert(name).inserted {
                        stack.append(def.body)
                    }
                case .bool, .int, .string:
                    break
            }
        }
        return (s0, s1)
    }

    // swiftlint:disable:next function_parameter_count
    static func premisesVacuousInBitWidth(
        premises: [Int],
        refs: Set<String>,
        module: TLAModule,
        sorts: [String: SymbolicSort],
        config: SymbolicConfig,
        budget: inout Budget
    ) throws(SymbolicError) -> Bool {
        guard !premises.isEmpty else { return false }
        let hasInt = refs.contains {
            if case .signedBV = sorts[$0] { return true }
            return false
        }
        guard hasInt else { return false }
        var b = SymbolicTermBuilder()
        b.declareStepVariables(variables: module.variables, sorts: sorts, step: 0)
        b.declareStepVariables(variables: module.variables, sorts: sorts, step: 1)
        for prem in premises {
            let req = SymbolicEncoder.Request(
                exprID: prem,
                module: module,
                sorts: sorts,
                config: config,
                currentStep: 0,
                nextStep: 1
            )
            b.assertTerm(try SymbolicEncoder.encodeChecked(req, builder: &b, budget: &budget).formula)
        }
        do {
            return try SMTSolver.checkModel(script: b.buildCheckSat(), budget: &budget).0 != .sat
        } catch {
            throw .solverFailed(error)
        }
    }
}
