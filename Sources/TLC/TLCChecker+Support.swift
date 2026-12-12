internal import FormalKernels
internal import FormalSupport
internal import TLACore

extension TLCChecker {
    struct LayerNode: Sendable {
        let state: TLAState
        let parent: Int?
        let depth: Int
    }

    static func resolveConstraintsShared(_ names: [String], in module: TLAModule) throws(TLAError) -> [(
        name: String, body: Int
    )] {
        var out: [(String, Int)] = []
        for name in names {
            guard let def = module.definitions[name] else { throw .evalError("CONSTRAINT `\(name)` not found") }
            out.append((name, def.body))
        }
        return out
    }

    static func resolveViewShared(_ viewName: String?, in module: TLAModule) throws(TLAError) -> Int? {
        guard let viewName else { return nil }
        guard let def = module.definitions[viewName] else { throw .evalError("VIEW `\(viewName)` not found") }
        return def.body
    }

    static func satisfiesConstraints(
        _ constraints: [(name: String, body: Int)],
        on state: TLAState,
        evaluator: inout TLAEvaluator
    ) throws(TLAError) -> Bool {
        for constraint in constraints {
            guard case .bool(let holds) = try evaluator.eval(constraint.body, state: state.values) else {
                throw .evalError("CONSTRAINT `\(constraint.name)` did not evaluate to Bool")
            }
            if !holds { return false }
        }
        return true
    }

    static func stateFingerprint(
        _ state: TLAState,
        viewBody: Int?,
        evaluator: inout TLAEvaluator
    ) throws(TLAError) -> Fingerprint128 {
        guard let viewBody else { return state.fingerprint128 }
        let projected = try evaluator.eval(viewBody, state: state.values)
        var buf: [UInt8] = []
        projected.appendCanonicalBytes(to: &buf)
        return Fingerprint128.hash(buf)
    }

    static func compilePredicates(
        _ preds: [(name: String, body: Int)],
        in module: TLAModule,
        constants: [String: TLAValue],
        budget: inout Budget
    ) throws(TLAError) -> [(name: String, program: TLABytecodeProgram)] {
        var out: [(String, TLABytecodeProgram)] = []
        out.reserveCapacity(preds.count)
        for pred in preds {
            let prog = try TLABytecodeCompiler.compile(
                exprID: pred.body,
                in: module,
                constants: constants,
                budget: &budget
            )
            out.append((pred.name, prog))
        }
        return out
    }

    static func checkCompiledInvariants(
        _ compiled: [(name: String, program: TLABytecodeProgram)],
        on state: TLAState,
        vm: inout TLABytecodeVM
    ) throws(TLAError) -> String? {
        for inv in compiled {
            guard case .bool(let holds) = try vm.evaluate(inv.program, state: state.values) else {
                throw .evalError("invariant `\(inv.name)` did not evaluate to Bool")
            }
            if !holds { return inv.name }
        }
        return nil
    }

    static func satisfiesCompiledConstraints(
        _ compiled: [(name: String, program: TLABytecodeProgram)],
        on state: TLAState,
        vm: inout TLABytecodeVM
    ) throws(TLAError) -> Bool {
        for constraint in compiled {
            guard case .bool(let holds) = try vm.evaluate(constraint.program, state: state.values) else {
                throw .evalError("CONSTRAINT `\(constraint.name)` did not evaluate to Bool")
            }
            if !holds { return false }
        }
        return true
    }

    /// Resolves `(initBody, nextBody)` from explicit `INIT`/`NEXT` or `SPECIFICATION Spec` (`Init /\ [][Next]_vars`).
    static func resolveInitNext(in module: TLAModule, config: TLAConfig) throws(TLAError) -> (
        initBody: Int, nextBody: Int
    ) {
        if let initName = config.initName, let nextName = config.nextName,
            let initDef = module.definitions[initName], let nextDef = module.definitions[nextName]
        {
            return (initDef.body, nextDef.body)
        }
        if let specName = config.specName, let specDef = module.definitions[specName],
            case .binary(.and, let lhs, let rhs) = module.exprs[specDef.body]
        {
            if case .boxAction(let action, _) = module.exprs[rhs] { return (lhs, action) }
            if case .boxAction(let action, _) = module.exprs[lhs] { return (rhs, action) }
        }
        throw .evalError("missing INIT/NEXT or `SPECIFICATION` (`Init /\\ [][Next]_vars`) in module `\(module.name)`")
    }

    static func resolveConstantsShared(_ raw: [String: String], budget: inout Budget) throws(TLAError) -> [String:
        TLAValue]
    {
        var constants: [String: TLAValue] = [:]
        for (name, rawExpr) in raw {
            let cfgMod = try TLAParser.parse("---- MODULE _Cfg ----\n_V == \(rawExpr)\n====", budget: &budget)
            if let def = cfgMod.definitions["_V"] {
                var eval = TLAEvaluator(module: cfgMod, constants: [:], allowModelValues: true, budget: budget)
                constants[name] = try eval.eval(def.body, state: [:])
                budget = eval.budget
            }
        }
        return constants
    }

    static func resolveInvariantsShared(_ names: [String], in module: TLAModule) throws(TLAError) -> [(
        name: String, body: Int
    )] {
        var out: [(String, Int)] = []
        for invName in names {
            guard let def = module.definitions[invName] else { throw .evalError("INVARIANT `\(invName)` not found") }
            out.append((invName, def.body))
        }
        return out
    }

    static func checkInvShared(
        _ invariants: [(name: String, body: Int)],
        on state: TLAState,
        evaluator: inout TLAEvaluator
    ) throws(TLAError) -> String? {
        for inv in invariants {
            guard case .bool(let holds) = try evaluator.eval(inv.body, state: state.values) else {
                throw .evalError("invariant `\(inv.name)` did not evaluate to Bool")
            }
            if !holds { return inv.name }
        }
        return nil
    }

    static func rebuildLayerTrace(endingAt index: Int, nodes: [LayerNode]) -> [TLAState] {
        var rev: [TLAState] = []
        var cur: Int? = index
        var steps = 0
        while let idx = cur, steps <= nodes.count {
            rev.append(nodes[idx].state)
            cur = nodes[idx].parent
            steps += 1
        }
        return rev.reversed()
    }
}
