internal import FormalSupport

extension LeanChecker {
    /// Computes same-block mutual visibility (only inductive types & their constructors/recursors
    /// may refer to each other within the same inductive declaration block).
    func sameBlockVisibility(for decl: LeanDeclaration) -> Set<LeanExactName> {
        let rootInd: String
        var set: Set<LeanExactName> = []
        switch decl {
            case .inductive(let info): rootInd = info.name
            case .constructor(let info):
                rootInd = info.inductiveName
                set.insert(LeanExactName(info.name))
            case .recursor(let info):
                rootInd = info.inductiveName
                set.insert(LeanExactName(info.name))
            default: return []
        }
        let siblings = env.mutualInductives[rootInd] ?? [rootInd]
        for sib in siblings {
            set.insert(LeanExactName(sib))
            if case .inductive(let indInfo) = env.declaration(sib) {
                for ctor in indInfo.constructors { set.insert(LeanExactName(ctor)) }
            }
            if case .recursor = decl {
                set.insert(LeanExactName("\(sib).rec"))
                for n in 1 ... 16 {
                    let cand = "\(sib).rec_\(n)"
                    if case .recursor(let rInfo) = env.declaration(cand),
                        leanExactStringEquals(rInfo.inductiveName, sib)
                    {
                        set.insert(LeanExactName(cand))
                    } else if n > 2 {
                        break
                    }
                }
            }
        }
        return set
    }

    /// Rejects duplicate universe parameter names in a declaration header (Report #12 `d2`).
    func validateDeclaredLevelParams(_ decl: LeanDeclaration) throws(LeanError) {
        let params = decl.levelParams
        if params.count > 1, Set(params.map(LeanExactName.init)).count != params.count {
            throw .typeMismatch(
                declaration: decl.name,
                detail: "duplicate universe parameter in declaration `\(decl.name)`"
            )
        }
    }

    /// Verifies that every `.constructor` belongs to its inductive's constructor list at `ctorIndex`
    /// AND was admitted in the same inductive block (blocks `c1`, `c3`, `j2`, `i5`).
    func validateConstructorAdmission(
        _ info: LeanDeclaration.ConstructorInfo,
        declIndex: Int,
        orderMap: [LeanExactName: Int]
    ) throws(LeanError) {
        guard case .inductive(let indInfo) = env.declaration(info.inductiveName) else {
            throw .unknownConstant(info.inductiveName)
        }
        guard info.ctorIndex >= 0, info.ctorIndex < indInfo.constructors.count,
            leanExactStringEquals(indInfo.constructors[info.ctorIndex], info.name)
        else {
            throw .typeMismatch(
                declaration: info.name,
                detail: "constructor `\(info.name)` is not listed at index \(info.ctorIndex) of `\(info.inductiveName)`"
            )
        }
        if let ctorBlock = env.inductiveBlockID[info.name] {
            guard env.inductiveBlockID[info.inductiveName] == ctorBlock else {
                throw .typeMismatch(
                    declaration: info.name,
                    detail: "constructor `\(info.name)` declared outside inductive block of `\(info.inductiveName)`"
                )
            }
        } else if let indIdx = orderMap[LeanExactName(info.inductiveName)], indIdx < declIndex {
            for between in (indIdx + 1) ..< declIndex {
                let betweenName = env.declarationOrder[between]
                switch env.declaration(betweenName) {
                    case .inductive, .constructor, .recursor: continue
                    default:
                        throw .typeMismatch(
                            declaration: info.name,
                            detail: "late constructor `\(info.name)` declared after `\(info.inductiveName)` block"
                        )
                }
            }
        }
    }

    /// Checks that `exprID` only references constants admitted BEFORE `declIndex`, never references
    /// `env.unsafeDeclarations` (F04, L2), and only mentions universe parameters in `allowedLevelParams` (`u2`).
    // swiftlint:disable:next function_parameter_count cyclomatic_complexity
    mutating func checkVisibilityAndSafety(
        rootExprID: Int,
        declName: String,
        declIndex: Int,
        orderMap: [LeanExactName: Int],
        allowedLevelParams: Set<LeanExactName>,
        allowSameBlock: Set<LeanExactName> = []
    ) throws(LeanError) {
        var stack: [Int] = [rootExprID]
        var visited: Set<Int> = []
        var checkedLevels: Set<Int> = []
        while let id = stack.popLast() {
            if !visited.insert(id).inserted { continue }
            do { try budget.consumeSteps(operation: "LeanChecker.checkVisibility") } catch { throw .limit(error) }
            switch try env.expr(id) {
                case .sort(let lvl):
                    try checkLevelParamsDeclared(
                        lvl,
                        allowed: allowedLevelParams,
                        declName: declName,
                        checked: &checkedLevels
                    )
                case .const(let refName, let lvls):
                    for lvl in lvls {
                        try checkLevelParamsDeclared(
                            lvl,
                            allowed: allowedLevelParams,
                            declName: declName,
                            checked: &checkedLevels
                        )
                    }
                    if env.unsafeDeclarations.contains(refName) {
                        throw .typeMismatch(
                            declaration: declName,
                            detail: "safe declaration `\(declName)` references unsafe/partial `\(refName)`"
                        )
                    }
                    let exactRef = LeanExactName(refName)
                    if allowSameBlock.contains(exactRef) { continue }
                    guard let refIdx = orderMap[exactRef], refIdx < declIndex else {
                        throw .unknownConstant(refName)
                    }
                case .app(let fn, let arg):
                    stack.append(fn)
                    stack.append(arg)
                case .lam(_, let domain, let body, _), .forallE(_, let domain, let body, _):
                    stack.append(domain)
                    stack.append(body)
                case .letE(_, let type, let value, let body):
                    stack.append(type)
                    stack.append(value)
                    stack.append(body)
                case .proj(let typeName, _, let structExpr):
                    if env.unsafeDeclarations.contains(typeName) {
                        throw .typeMismatch(
                            declaration: declName,
                            detail: "safe declaration `\(declName)` projects unsafe inductive `\(typeName)`"
                        )
                    }
                    let exactType = LeanExactName(typeName)
                    if !allowSameBlock.contains(exactType) {
                        guard let refIdx = orderMap[exactType], refIdx < declIndex else {
                            throw .unknownConstant(typeName)
                        }
                    }
                    stack.append(structExpr)
                case .bvar, .fvar, .litNat, .litStr:
                    break
            }
        }
    }

    // swiftlint:disable:next function_parameter_count
    mutating func checkRecursorRulesVisibility(
        _ recInfo: LeanDeclaration.RecursorInfo,
        declName: String,
        declIndex: Int,
        orderMap: [LeanExactName: Int],
        allowedLevels: Set<LeanExactName>,
        allowBlock: Set<LeanExactName>
    ) throws(LeanError) {
        for rhs in recInfo.rules.values {
            try checkVisibilityAndSafety(
                rootExprID: rhs,
                declName: declName,
                declIndex: declIndex,
                orderMap: orderMap,
                allowedLevelParams: allowedLevels,
                allowSameBlock: allowBlock
            )
        }
    }

    private mutating func checkLevelParamsDeclared(
        _ levelID: Int,
        allowed: Set<LeanExactName>,
        declName: String,
        checked: inout Set<Int>
    ) throws(LeanError) {
        if !env.hasLevelParam(levelID) || checked.contains(levelID) { return }
        var stack = [levelID]
        while let id = stack.popLast() {
            if !env.hasLevelParam(id) || !checked.insert(id).inserted { continue }
            do { try budget.consumeSteps(operation: "LeanChecker.checkLevelParams") } catch { throw .limit(error) }
            switch try env.level(id) {
                case .zero: break
                case .param(let p):
                    guard allowed.contains(LeanExactName(p)) else {
                        throw .typeMismatch(
                            declaration: declName,
                            detail: "undeclared universe parameter `\(p)` in `\(declName)`"
                        )
                    }
                case .succ(let inner):
                    stack.append(inner)
                case .max(let l, let r), .imax(let l, let r):
                    stack.append(l)
                    stack.append(r)
            }
        }
    }
}
