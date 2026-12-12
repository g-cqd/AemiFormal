public import FormalSupport

/// Independent, non-recursive Lean 4 Calculus of Inductive Constructions kernel checker (Roadmap 0020).
///
/// Verifies every declaration's type is a valid `Sort`, checks every `#DEF` and `#THM` proof term
/// against its declared type via β/ζ/δ reduction, η-conversion, and universe equivalence, and audits
/// transitive axiom dependencies against an allowlist (`sorryAx` is always rejected).
public struct LeanChecker: Sendable {
    public static let standardAxioms: Set<String> = ["propext", "Classical.choice", "Quot.sound"]

    public struct Report: Hashable, Sendable {
        public let checkedDeclarations: Int
        public let axiomsByDeclaration: [String: [String]]

        public init(checkedDeclarations: Int, axiomsByDeclaration: [String: [String]]) {
            self.checkedDeclarations = checkedDeclarations
            self.axiomsByDeclaration = axiomsByDeclaration
        }
    }

    private enum InferFrame {
        case infer(Int)
        case storeInfer(Int)
        case finishApp(argExpr: Int)
        case finishLam(name: String, domain: Int, info: LeanExpr.BinderInfo, fvarID: Int)
        case finishForall
        case finishProj(typeName: String, fieldIndex: Int, structExpr: Int)
        case checkPropField(typeName: String, fieldIndex: Int)
        case checkArg(expectedDomain: Int, bodyExpr: Int, argExpr: Int)
        case checkLetVal(expectedType: Int, bodyExpr: Int)
    }

    public var env: LeanEnvironment
    public var budget: Budget
    var currentDeclName: String = ""
    var whnfCache: [Int: Int] = [:]
    var whnfCoreCache: [Int: Int] = [:]
    var inferCache: [Int: Int] = [:]
    var equivParent: [Int: Int] = [:]
    var failedDefEq: Set<UInt64> = []
    private var inferStackBuf: [InferFrame] = []
    private var inferResultsBuf: [Int] = []

    public init(env: LeanEnvironment, budget: Budget = Budget()) {
        self.env = env
        self.budget = budget
        self.inferStackBuf.reserveCapacity(32)
        self.inferResultsBuf.reserveCapacity(16)
    }

    /// Checks all declarations in `env` in declaration order and audits transitive axioms.
    public mutating func checkAll(allowedAxioms: Set<String> = standardAxioms) throws(LeanError) -> Report {
        let axiomsMap = try checkRange(0 ..< env.declarationOrder.count, allowedAxioms: allowedAxioms)
        return Report(checkedDeclarations: env.declarationOrder.count, axiomsByDeclaration: axiomsMap)
    }

    /// Iteratively infers the CIC type of `exprID` using an explicit continuation stack (zero recursion)
    /// and per-declaration DAG memoization (`inferCache`).
    public mutating func inferType(_ exprID: Int) throws(LeanError) -> Int {
        if !inferCache.isEmpty, let cached = inferCache[exprID] { return cached }
        if let fast = try quickLeafType(exprID) { return fast }
        var stack: [InferFrame] = []
        var results: [Int] = []
        swap(&stack, &inferStackBuf)
        swap(&results, &inferResultsBuf)
        defer {
            if !stack.isEmpty { stack.removeAll(keepingCapacity: true) }
            if !results.isEmpty { results.removeAll(keepingCapacity: true) }
            swap(&stack, &inferStackBuf)
            swap(&results, &inferResultsBuf)
        }
        stack.append(.infer(exprID))

        while let frame = stack.popLast() {
            do {
                try budget.consumeSteps(operation: "LeanChecker.inferType")
                try budget.checkDepth(stack.count, operation: "LeanChecker.inferType")
            } catch {
                throw .limit(error)
            }
            switch frame {
                case .infer(let id):
                    if let cached = inferCache[id] {
                        results.append(cached)
                    } else {
                        stack.append(.storeInfer(id))
                        try stepInferExpr(id, stack: &stack, results: &results)
                    }
                case .storeInfer(let id):
                    if let inferred = results.last {
                        inferCache[id] = inferred
                    }
                default:
                    try stepInferContinuation(frame, stack: &stack, results: &results)
            }
        }
        guard let finalType = results.last else { throw .invalidIndex(kind: "infer", index: exprID) }
        return finalType
    }

    private mutating func stepInferExpr(
        _ id: Int,
        stack: inout [InferFrame],
        results: inout [Int]
    ) throws(LeanError) {
        switch try env.expr(id) {
            case .bvar(let idx):
                throw .unknownBoundVariable(idx)
            case .fvar(_, _, let type):
                results.append(type)
            case .sort(let lvl):
                let next = try env.internLevel(.succ(lvl), budget: &budget)
                results.append(try env.internExpr(.sort(level: next), budget: &budget))
            case .const(let name, let lvls):
                results.append(try instantiateConstType(name: name, levels: lvls))
            case .app(let fn, let arg):
                stack.append(.finishApp(argExpr: arg))
                stack.append(.infer(fn))
            case .lam(let name, let domain, let body, let info):
                let fvar = try env.freshFVar(name: name, type: domain, budget: &budget)
                let openedBody = try env.instantiate(body, with: fvar, budget: &budget)
                stack.append(.finishLam(name: name, domain: domain, info: info, fvarID: fvar))
                stack.append(.infer(openedBody))
                stack.append(.infer(domain))
            case .forallE(let name, let domain, let body, _):
                let fvar = try env.freshFVar(name: name, type: domain, budget: &budget)
                let openedBody = try env.instantiate(body, with: fvar, budget: &budget)
                stack.append(.finishForall)
                stack.append(.infer(openedBody))
                stack.append(.infer(domain))
            case .letE(_, let type, let value, let body):
                let substituted = try env.instantiate(body, with: value, budget: &budget)
                stack.append(.checkLetVal(expectedType: type, bodyExpr: substituted))
                stack.append(.infer(value))
                stack.append(.infer(type))
            case .proj(let typeName, let index, let structExpr):
                stack.append(.finishProj(typeName: typeName, fieldIndex: index, structExpr: structExpr))
                stack.append(.infer(structExpr))
            case .litNat:
                guard env.declarations["Nat"] != nil else { throw .unknownConstant("Nat") }
                results.append(try env.internExpr(.const(name: "Nat", levels: []), budget: &budget))
            case .litStr:
                guard env.declarations["String"] != nil else { throw .unknownConstant("String") }
                results.append(try env.internExpr(.const(name: "String", levels: []), budget: &budget))
        }
    }

    private mutating func instantiateConstType(name: String, levels: [Int]) throws(LeanError) -> Int {
        guard let decl = env.declarations[name] else { throw .unknownConstant(name) }
        guard decl.levelParams.count == levels.count else {
            throw .universeCountMismatch(name: name, expected: decl.levelParams.count, actual: levels.count)
        }
        var subst: [String: Int] = [:]
        for (param, lvl) in zip(decl.levelParams, levels) { subst[param] = lvl }
        return try env.instantiateExprLevels(decl.type, subst: subst, budget: &budget)
    }

    private mutating func stepInferContinuation(
        _ frame: InferFrame,
        stack: inout [InferFrame],
        results: inout [Int]
    ) throws(LeanError) {
        switch frame {
            case .infer, .storeInfer:
                break
            case .finishApp(let argExpr):
                guard let fnType = results.popLast() else { throw .invalidIndex(kind: "infer-stack", index: 0) }
                let reduced = try whnf(fnType)
                guard case .forallE(_, let domain, let body, _) = try env.expr(reduced) else {
                    throw .expectedFunction("application head is not a function")
                }
                stack.append(.checkArg(expectedDomain: domain, bodyExpr: body, argExpr: argExpr))
                stack.append(.infer(argExpr))
            case .checkArg(let expectedDomain, let bodyExpr, let argExpr):
                guard let argType = results.popLast() else { throw .invalidIndex(kind: "infer-stack", index: 0) }
                guard try isDefEq(argType, expectedDomain) else {
                    throw .typeMismatch(
                        declaration: currentDeclName.isEmpty ? "app" : currentDeclName,
                        detail: "argument type does not match parameter domain"
                    )
                }
                results.append(try env.instantiate(bodyExpr, with: argExpr, budget: &budget))
            case .finishLam(let name, let domain, let info, let fvarID):
                guard let bodyType = results.popLast(), let domSort = results.popLast() else {
                    throw .invalidIndex(kind: "infer-stack", index: 0)
                }
                guard case .sort = try env.expr(try whnf(domSort)) else {
                    throw .expectedSort("lambda domain `\(name)` is not a Sort")
                }
                let abstracted = try env.abstractFVar(bodyType, fvarID: fvarID, budget: &budget)
                results.append(
                    try env.internExpr(
                        .forallE(name: name, domain: domain, body: abstracted, info: info),
                        budget: &budget
                    )
                )
            case .finishProj(let typeName, let fieldIndex, let structExpr):
                guard let structType = results.popLast() else { throw .invalidIndex(kind: "infer-stack", index: 0) }
                let projInfo = try resolveProjField(
                    typeName: typeName,
                    fieldIndex: fieldIndex,
                    structExpr: structExpr,
                    structType: structType
                )
                results.append(projInfo.fieldDomain)
                for (idx, fieldToCheck) in projInfo.requiredPropFields.enumerated() {
                    stack.append(.checkPropField(typeName: typeName, fieldIndex: idx))
                    stack.append(.infer(fieldToCheck))
                }
            case .checkPropField(let typeName, let fieldIndex):
                guard let fieldSortRaw = results.popLast() else { throw .invalidIndex(kind: "infer-stack", index: 0) }
                let fieldSort = try whnf(fieldSortRaw)
                guard case .sort(let fieldLvl) = try env.expr(fieldSort),
                    try env.isLevelEquiv(fieldLvl, 0, budget: &budget)
                else {
                    throw .typeMismatch(
                        declaration: "proj",
                        detail: "cannot project non-Prop field `\(typeName).\(fieldIndex)` from a Prop structure"
                    )
                }
            case .finishForall:
                guard let bodySort = results.popLast(), let domSort = results.popLast() else {
                    throw .invalidIndex(kind: "infer-stack", index: 0)
                }
                guard case .sort(let u) = try env.expr(try whnf(domSort)),
                    case .sort(let v) = try env.expr(try whnf(bodySort))
                else { throw .expectedSort("forall domain or codomain is not a Sort") }
                let lvl = try env.internLevel(.imax(u, v), budget: &budget)
                results.append(try env.internExpr(.sort(level: lvl), budget: &budget))
            case .checkLetVal(let expectedType, let bodyExpr):
                guard let valType = results.popLast(), let typeSort = results.popLast() else {
                    throw .invalidIndex(kind: "infer-stack", index: 0)
                }
                guard case .sort = try env.expr(try whnf(typeSort)) else {
                    throw .expectedSort("let binding type is not a Sort")
                }
                guard try isDefEq(valType, expectedType) else {
                    throw .typeMismatch(declaration: "let", detail: "let value does not match declared type")
                }
                stack.append(.infer(bodyExpr))
        }
    }
}
