internal import FormalSupport

extension SMTSolver {
    enum ScalarValue {
        case bool(SATLiteral)
        case bv([SATLiteral])

        var asBitValue: BitValue {
            switch self {
                case .bool(let l): return .bool(l)
                case .bv(let b): return .bv(b)
            }
        }
    }

    struct ArrayState {
        var baseID: Int
        var indexSort: SMTSort.ScalarSort
        var elementSort: SMTSort.ScalarSort
        /// Optional uniform default value for extensional constant arrays (`((as const (Array K V)) val)`).
        var defaultValue: ScalarValue?
        /// Functional store chain on top of `baseID` (oldest first, newest last).
        var stores: [(index: ScalarValue, value: ScalarValue)] = []
    }

    struct FuncDecl {
        var params: [SMTSort]
        var result: SMTSort
    }

    struct FuncDef {
        var params: [SMTCommand.Param]
        var result: SMTSort
        var body: Int
    }

    /// Holds Ackermannization state for `QF_ABV` base-array reads and `QF_UF` uninterpreted functions.
    struct TheoryContext {
        var nextArrayBaseID = 0
        var arrayReads: [Int: [(index: ScalarValue, value: ScalarValue)]] = [:]
        var ufDecls: [String: FuncDecl] = [:]
        var ufDefs: [String: FuncDef] = [:]
        var ufApps: [String: [(args: [ScalarValue], result: ScalarValue)]] = [:]

        mutating func freshArray(index: SMTSort.ScalarSort, element: SMTSort.ScalarSort) -> ArrayState {
            let id = nextArrayBaseID
            nextArrayBaseID += 1
            return ArrayState(baseID: id, indexSort: index, elementSort: element)
        }

        mutating func constArray(
            index: SMTSort.ScalarSort,
            element: SMTSort.ScalarSort,
            defaultValue: ScalarValue
        ) -> ArrayState {
            let id = nextArrayBaseID
            nextArrayBaseID += 1
            return ArrayState(baseID: id, indexSort: index, elementSort: element, defaultValue: defaultValue)
        }

        mutating func freshScalar(
            _ sort: SMTSort.ScalarSort,
            blaster: inout BitBlaster,
            budget: inout Budget
        ) throws(SATError) -> ScalarValue {
            switch sort {
                case .bool: return .bool(try blaster.aig.freshLiteral(budget: &budget))
                case .bitVec(let w): return .bv(try blaster.freshBV(width: w, budget: &budget))
            }
        }

        func scalarEq(
            _ a: ScalarValue,
            _ b: ScalarValue,
            blaster: inout BitBlaster,
            budget: inout Budget
        ) throws(SATError) -> SATLiteral {
            switch (a, b) {
                case (.bool(let x), .bool(let y)):
                    return try blaster.aig.iff(x, y, budget: &budget)
                case (.bv(let x), .bv(let y)):
                    return try blaster.bvEq(x, y, budget: &budget)
                default:
                    throw .typeError("scalar sort mismatch in equality")
            }
        }

        func scalarIte(
            _ cond: SATLiteral,
            _ t: ScalarValue,
            _ e: ScalarValue,
            blaster: inout BitBlaster,
            budget: inout Budget
        ) throws(SATError) -> ScalarValue {
            switch (t, e) {
                case (.bool(let a), .bool(let b)):
                    return .bool(try blaster.aig.ite(cond, a, b, budget: &budget))
                case (.bv(let a), .bv(let b)):
                    return .bv(try blaster.bvIte(cond, a, b, budget: &budget))
                default:
                    throw .typeError("scalar sort mismatch in ite")
            }
        }

        /// Evaluates `(select arr idx)` via exact McCarthy read-over-write lowering + base-array Ackermannization.
        /// Extensional constant arrays skip Ackermannization completely and start directly from `defaultValue`.
        mutating func select(
            _ arr: ArrayState,
            at idx: ScalarValue,
            blaster: inout BitBlaster,
            budget: inout Budget
        ) throws(SATError) -> ScalarValue {
            let baseVal: ScalarValue
            if let def = arr.defaultValue {
                baseVal = def
            } else {
                // Base read `select(baseID, idx)` with functional congruence against all prior reads on `baseID`.
                let fresh = try freshScalar(arr.elementSort, blaster: &blaster, budget: &budget)
                let prevReads = arrayReads[arr.baseID] ?? []
                for (prevIdx, prevVal) in prevReads {
                    let idxEq = try scalarEq(idx, prevIdx, blaster: &blaster, budget: &budget)
                    let valEq = try scalarEq(fresh, prevVal, blaster: &blaster, budget: &budget)
                    blaster.aig.assertTrue(try blaster.aig.implies(idxEq, valEq, budget: &budget))
                }
                arrayReads[arr.baseID, default: []].append((idx, fresh))
                baseVal = fresh
            }

            // Fold store chain oldest -> newest: later stores shadow earlier ones on equal index.
            var cur = baseVal
            for (sIdx, sVal) in arr.stores {
                let hit = try scalarEq(idx, sIdx, blaster: &blaster, budget: &budget)
                cur = try scalarIte(hit, sVal, cur, blaster: &blaster, budget: &budget)
            }
            return cur
        }

        /// Evaluates `(store arr idx val)` by extending the functional store chain in O(1).
        func store(_ arr: ArrayState, at idx: ScalarValue, value: ScalarValue) throws(SATError) -> ArrayState {
            var next = arr
            next.stores.append((idx, value))
            return next
        }

        /// Evaluates `(= a b)` for two arrays via finite extensionality over all stored/read indices + witness.
        mutating func arrayEq(
            _ a: ArrayState,
            _ b: ArrayState,
            blaster: inout BitBlaster,
            budget: inout Budget
        ) throws(SATError) -> SATLiteral {
            guard a.indexSort == b.indexSort, a.elementSort == b.elementSort else {
                throw .typeError("array sort mismatch in equality")
            }
            if a.baseID == b.baseID && a.stores.isEmpty && b.stores.isEmpty {
                return blaster.aig.trueLit
            }
            var indices: [ScalarValue] = [try freshScalar(a.indexSort, blaster: &blaster, budget: &budget)]
            for s in a.stores { indices.append(s.index) }
            for s in b.stores { indices.append(s.index) }
            for r in arrayReads[a.baseID] ?? [] { indices.append(r.index) }
            for r in arrayReads[b.baseID] ?? [] { indices.append(r.index) }

            var eqLits: [SATLiteral] = []
            for idx in indices {
                let va = try select(a, at: idx, blaster: &blaster, budget: &budget)
                let vb = try select(b, at: idx, blaster: &blaster, budget: &budget)
                eqLits.append(try scalarEq(va, vb, blaster: &blaster, budget: &budget))
            }
            return try blaster.aig.andAll(eqLits, budget: &budget)
        }

        /// Evaluates an uninterpreted function call `f(args...)` with exact functional congruence axioms.
        mutating func applyUF(
            name: String,
            args: [ScalarValue],
            blaster: inout BitBlaster,
            budget: inout Budget
        ) throws(SATError) -> ScalarValue {
            guard let decl = ufDecls[name] else { throw .unsupportedOperator("SMT operator `\(name)`") }
            guard args.count == decl.params.count else {
                throw .typeError("UF `\(name)` arity mismatch: expected \(decl.params.count), got \(args.count)")
            }
            guard let resSort = decl.result.asScalar else {
                throw .typeError("UF `\(name)` returning Array sort is not supported")
            }
            let res = try freshScalar(resSort, blaster: &blaster, budget: &budget)
            let prevCalls = ufApps[name] ?? []
            for (prevArgs, prevRes) in prevCalls {
                var argEqs: [SATLiteral] = []
                for (x, y) in zip(args, prevArgs) {
                    argEqs.append(try scalarEq(x, y, blaster: &blaster, budget: &budget))
                }
                let allEq = try blaster.aig.andAll(argEqs, budget: &budget)
                let resEq = try scalarEq(res, prevRes, blaster: &blaster, budget: &budget)
                blaster.aig.assertTrue(try blaster.aig.implies(allEq, resEq, budget: &budget))
            }
            ufApps[name, default: []].append((args, res))
            return res
        }

        /// Array `ite(cond, a, b)` implemented lazily as a fresh array constrained to match `a` or `b` at any read.
        mutating func arrayIte(
            _ cond: SATLiteral,
            _ thenArr: ArrayState,
            _ elseArr: ArrayState,
            blaster: inout BitBlaster,
            budget: inout Budget
        ) throws(SATError) -> ArrayState {
            guard thenArr.indexSort == elseArr.indexSort, thenArr.elementSort == elseArr.elementSort else {
                throw .typeError("`ite` array sort mismatch")
            }
            if cond == blaster.aig.trueLit { return thenArr }
            if cond == blaster.aig.falseLit { return elseArr }
            let out = freshArray(index: thenArr.indexSort, element: thenArr.elementSort)
            let eqThen = try arrayEq(out, thenArr, blaster: &blaster, budget: &budget)
            let eqElse = try arrayEq(out, elseArr, blaster: &blaster, budget: &budget)
            blaster.aig.assertTrue(try blaster.aig.implies(cond, eqThen, budget: &budget))
            blaster.aig.assertTrue(try blaster.aig.implies(blaster.aig.not(cond), eqElse, budget: &budget))
            return out
        }
    }
}
