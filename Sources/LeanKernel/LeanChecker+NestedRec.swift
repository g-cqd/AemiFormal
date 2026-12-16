internal import FormalSupport

extension LeanChecker {
    struct NestedMotiveInfo {
        let fvar: Int
        let targetInd: String
        let targetLevels: [Int]
        let targetParams: [Int]
        let numIndices: Int
    }

    struct NestedRecContext {
        let rec: LeanDeclaration.RecursorInfo
        let majorInd: LeanDeclaration.InductiveInfo
        let majorLevels: [Int]
        let majorParams: [Int]
        let prefixFVars: [Int]
        let minorCtor: [Int: String]
        let retMotive: Int
        let motiveByTarget: [String: NestedMotiveInfo]
    }

    /// Fully validates a multi-motive nested/mutual recursor's motives, minor premises, major
    /// premise, return type (`isDefEq`), and every reduction rule RHS (`isDefEq` against
    /// `retMotive ctorIndices... (ctor params fields...)`) — closes Report #17 `r8`/`r9` & Report #18 `r10`/`r11`!
    mutating func validateNestedRecursorShape(_ rec: LeanDeclaration.RecursorInfo) throws(LeanError) {
        guard case .inductive(let baseInd) = env.declarations[rec.inductiveName] else {
            throw .unknownConstant(rec.inductiveName)
        }
        let blockInds = env.mutualInductives[baseInd.name] ?? [baseInd.name]
        var cur = rec.type
        let paramFVars = try peelBinders(&cur, count: rec.numParams, recName: rec.name, label: "param")
        let motives = try peelNestedMotiveBinders(&cur, count: rec.numMotives, blockInds: blockInds, recName: rec.name)
        let motiveMap = Dictionary(uniqueKeysWithValues: motives.map { ($0.fvar, $0) })
        let minorMeta = try peelNestedMinorBinders(
            &cur,
            count: rec.numMinors,
            motiveMap: motiveMap,
            motives: motives,
            recName: rec.name
        )
        let idxFVars = try peelBinders(&cur, count: rec.numIndices, recName: rec.name, label: "index")
        guard case .forallE(let majN, let majDom, let retBody, _) = try whnfExpr(cur) else {
            throw .typeMismatch(declaration: rec.name, detail: "nested recursor `\(rec.name)` missing major premise")
        }
        let (majorInd, majorLevels, majorParams) = try resolveBlockTargetType(
            majDom,
            blockInds: blockInds,
            recName: rec.name,
            role: "major premise"
        )
        let majFV = try env.freshFVar(name: majN, type: majDom, budget: &budget)
        let retType = try env.instantiate(retBody, with: majFV, budget: &budget)
        let reducedRet = try whnf(retType)
        let (retHead, _) = try collectAppSpine(reducedRet)
        guard let retMotiveInfo = motiveMap[retHead], retMotiveInfo.targetInd == majorInd.name else {
            throw .typeMismatch(
                declaration: rec.name,
                detail: "nested recursor `\(rec.name)` return type motive does not match major premise inductive"
            )
        }
        let expectedRet = try applyArgs(retHead, args: idxFVars + [majFV])
        guard try isDefEq(retType, expectedRet) else {
            throw .typeMismatch(
                declaration: rec.name,
                detail: "nested recursor `\(rec.name)` return type does not equal `motive indices... major`"
            )
        }
        let ctx = NestedRecContext(
            rec: rec,
            majorInd: majorInd,
            majorLevels: majorLevels,
            majorParams: majorParams,
            prefixFVars: paramFVars + motives.map(\.fvar) + minorMeta.fvars,
            minorCtor: minorMeta.minorCtor,
            retMotive: retHead,
            motiveByTarget: Dictionary(uniqueKeysWithValues: motives.map { ($0.targetInd, $0) })
        )
        try validateNestedRecursorRules(ctx)
    }

    private mutating func resolveBlockTargetType(
        _ typeExpr: Int,
        blockInds: Set<String>,
        recName: String,
        role: String
    ) throws(LeanError) -> (ind: LeanDeclaration.InductiveInfo, levels: [Int], params: [Int]) {
        let reduced = try whnf(typeExpr)
        let (head, args) = try collectAppSpine(reduced)
        guard case .const(let indName, let lvls) = try env.expr(head),
            case .inductive(let indInfo) = env.declarations[indName],
            args.count >= indInfo.numParams
        else {
            throw .typeMismatch(
                declaration: recName,
                detail: "nested recursor `\(recName)` \(role) is not an inductive type application"
            )
        }
        let isValidTarget =
            blockInds.contains(indName)
            || args.contains(where: { arg in
                blockInds.contains(where: { (try? mentionsConst(arg, name: $0)) == true })
            })
        guard isValidTarget else {
            throw .typeMismatch(
                declaration: recName,
                detail: "nested recursor `\(recName)` \(role) `\(indName)` is unrelated to inductive block"
            )
        }
        return (indInfo, lvls, Array(args.prefix(indInfo.numParams)))
    }

    private mutating func peelBinders(_ cur: inout Int, count: Int, recName: String, label: String) throws(LeanError)
        -> [Int]
    {
        var out: [Int] = []
        for idx in 0 ..< count {
            guard case .forallE(let n, let d, let b, _) = try whnfExpr(cur) else {
                throw .typeMismatch(
                    declaration: recName,
                    detail: "nested recursor `\(recName)` missing \(label) #\(idx)"
                )
            }
            let fv = try env.freshFVar(name: n, type: d, budget: &budget)
            out.append(fv)
            cur = try env.instantiate(b, with: fv, budget: &budget)
        }
        return out
    }

    private mutating func peelNestedMotiveBinders(
        _ cur: inout Int,
        count: Int,
        blockInds: Set<String>,
        recName: String
    ) throws(LeanError) -> [NestedMotiveInfo] {
        var out: [NestedMotiveInfo] = []
        for idx in 0 ..< count {
            guard case .forallE(let n, let d, let b, _) = try whnfExpr(cur) else {
                throw .typeMismatch(declaration: recName, detail: "nested recursor `\(recName)` missing motive #\(idx)")
            }
            var mCur = d
            var domains: [Int] = []
            while case .forallE(let mn, let md, let mb, _) = try whnfExpr(mCur) {
                domains.append(md)
                let mfv = try env.freshFVar(name: mn, type: md, budget: &budget)
                mCur = try env.instantiate(mb, with: mfv, budget: &budget)
            }
            guard case .sort = try whnfExpr(mCur), let majorDom = domains.last else {
                throw .typeMismatch(
                    declaration: recName,
                    detail: "nested recursor `\(recName)` motive #\(idx) must take a target major and return a Sort"
                )
            }
            let (tInd, tLvls, tParams) = try resolveBlockTargetType(
                majorDom,
                blockInds: blockInds,
                recName: recName,
                role: "motive #\(idx)"
            )
            guard domains.count == tInd.numIndices + 1 else {
                throw .typeMismatch(
                    declaration: recName,
                    detail: "nested recursor `\(recName)` motive #\(idx) index count mismatch"
                )
            }
            let fv = try env.freshFVar(name: n, type: d, budget: &budget)
            out.append(
                NestedMotiveInfo(
                    fvar: fv,
                    targetInd: tInd.name,
                    targetLevels: tLvls,
                    targetParams: tParams,
                    numIndices: tInd.numIndices
                )
            )
            cur = try env.instantiate(b, with: fv, budget: &budget)
        }
        return out
    }

    mutating func inductiveHasNestedConstructorField(_ indInfo: LeanDeclaration.InductiveInfo) throws(LeanError) -> Bool
    {
        for ctorName in indInfo.constructors {
            guard case .constructor(let ctorInfo) = env.declarations[ctorName] else { continue }
            var cur = ctorInfo.type
            for _ in 0 ..< ctorInfo.numParams {
                guard case .forallE(let n, let d, let b, _) = try whnfExpr(cur) else { break }
                cur = try env.instantiate(
                    b,
                    with: try env.freshFVar(name: n, type: d, budget: &budget),
                    budget: &budget
                )
            }
            for _ in 0 ..< ctorInfo.numFields {
                guard case .forallE(let n, let dom, let b, _) = try whnfExpr(cur) else { break }
                var fCur = dom
                while case .forallE(let fn, let fd, let fb, _) = try whnfExpr(fCur) {
                    fCur = try env.instantiate(
                        fb,
                        with: try env.freshFVar(name: fn, type: fd, budget: &budget),
                        budget: &budget
                    )
                }
                let reducedField = try whnf(fCur)
                let (head, args) = try collectAppSpine(reducedField)
                if case .const(let outerName, _) = try env.expr(head), outerName != indInfo.name,
                    case .inductive = env.declarations[outerName],
                    args.contains(where: { (try? mentionsConst($0, name: indInfo.name)) == true })
                {
                    return true
                }
                cur = try env.instantiate(
                    b,
                    with: try env.freshFVar(name: n, type: dom, budget: &budget),
                    budget: &budget
                )
            }
        }
        return false
    }

    func mentionsConst(_ root: Int, name target: String) throws(LeanError) -> Bool {
        var stack = [root]
        var visited: Set<Int> = []
        while let id = stack.popLast() {
            if !visited.insert(id).inserted { continue }
            switch try env.expr(id) {
                case .const(let n, _): if n == target { return true }
                case .app(let f, let a):
                    stack.append(f)
                    stack.append(a)
                case .lam(_, let d, let b, _), .forallE(_, let d, let b, _):
                    stack.append(d)
                    stack.append(b)
                case .letE(_, let t, let v, let b):
                    stack.append(t)
                    stack.append(v)
                    stack.append(b)
                case .proj(_, _, let s): stack.append(s)
                default: break
            }
        }
        return false
    }
}
