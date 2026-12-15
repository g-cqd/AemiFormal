public import FormalSupport
public import TLACore

extension TLCChecker {
    /// Checks a `.cfg` `PROPERTY` under strict TLA+ semantics (Report #14 B `U01`, `U02`):
    /// `[][Action]_vars` over every reachable transition, or `Init => P` for a state predicate.
    public static func checkProperty(
        module: TLAModule,
        config: TLAConfig,
        property propertyName: String,
        budget: inout Budget
    ) throws(TLAError) -> TLCResult {
        let (initBody, nextBody) = try resolveInitNext(in: module, config: config)
        guard let propDef = module.definitions[propertyName] else {
            throw .evalError("missing PROPERTY `\(propertyName)`")
        }
        if case .boxAction(let actionBody, _) = module.exprs[propDef.body] {
            return try checkBoxActionProperty(
                name: propertyName,
                bodies: (initBody, nextBody, actionBody),
                module: module,
                config: config,
                budget: &budget
            )
        }
        let constants = try resolveConstantsShared(config.constants, in: module, budget: &budget)
        let constraints = try resolveConstraintsShared(config.constraints, in: module)
        var eval = TLAEvaluator(module: module, constants: constants, budget: budget)
        var checked = 0
        for state in try eval.initialStates(predicate: initBody)
        where try satisfiesConstraints(constraints, on: state, evaluator: &eval) {
            checked += 1
            guard case .bool(let ok) = try eval.eval(propDef.body, state: state.values) else {
                throw .evalError("PROPERTY `\(propertyName)` did not evaluate to Bool")
            }
            if !ok {
                budget = eval.budget
                return TLCResult(
                    verdict: .livenessViolated(name: propertyName, stem: [state], cycle: [state]),
                    distinctStates: checked,
                    transitionsChecked: 0,
                    diameter: 0
                )
            }
        }
        budget = eval.budget
        return TLCResult(verdict: .ok, distinctStates: checked, transitionsChecked: 0, diameter: 0)
    }
}
