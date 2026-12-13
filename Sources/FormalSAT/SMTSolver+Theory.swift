internal import FormalSupport

extension SMTSolver {
    enum ScalarValue: Equatable {
        case bool(SATLiteral)
        case bv([SATLiteral])

        var asBitValue: BitValue {
            switch self {
                case .bool(let l): return .bool(l)
                case .bv(let b): return .bv(b)
            }
        }
    }

    /// Arena-indexed functional array DAG node (ADR-0003: zero recursion, O(1) `store` & `ite`!).
    enum ArrayNode {
        case base(id: Int)
        case const(defaultValue: ScalarValue)
        case store(parent: Int, index: ScalarValue, value: ScalarValue)
        case ite(cond: SATLiteral, thenNode: Int, elseNode: Int)
    }

    struct ArrayState {
        var nodeID: Int
        var indexSort: SMTSort.ScalarSort
        var elementSort: SMTSort.ScalarSort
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

    /// Holds lazy DAG array arena + Ackermannization state for `QF_ABV` and `QF_UF`.
    struct TheoryContext {
        var nextArrayBaseID = 0
        var arrayNodes: [ArrayNode] = []
        var arrayReads: [Int: [(index: ScalarValue, value: ScalarValue)]] = [:]
        var ufDecls: [String: FuncDecl] = [:]
        var ufDefs: [String: FuncDef] = [:]
        var ufApps: [String: [(args: [ScalarValue], result: ScalarValue)]] = [:]

        mutating func freshArray(index: SMTSort.ScalarSort, element: SMTSort.ScalarSort) -> ArrayState {
            let baseID = nextArrayBaseID
            nextArrayBaseID += 1
            let nodeID = arrayNodes.count
            arrayNodes.append(.base(id: baseID))
            return ArrayState(nodeID: nodeID, indexSort: index, elementSort: element)
        }

        mutating func constArray(
            index: SMTSort.ScalarSort,
            element: SMTSort.ScalarSort,
            defaultValue: ScalarValue
        ) -> ArrayState {
            let nodeID = arrayNodes.count
            arrayNodes.append(.const(defaultValue: defaultValue))
            return ArrayState(nodeID: nodeID, indexSort: index, elementSort: element)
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
            if a == b { return blaster.aig.trueLit }
            switch (a, b) {
                case (.bool(let x), .bool(let y)):
                    return try blaster.aig.iff(x, y, budget: &budget)
                case (.bv(let x), .bv(let y)):
                    return try blaster.bvEq(x, y, budget: &budget)
                default:
                    throw .typeError("scalar sort mismatch in equality")
            }
        }

        /// Fast syntactic disequality check for constant bit-vectors/booleans (0 AIG nodes!).
        private func definitelyDistinct(_ a: ScalarValue, _ b: ScalarValue, aig: AIGBuilder) -> Bool {
            switch (a, b) {
                case (.bool(let x), .bool(let y)):
                    return x == aig.not(y)
                case (.bv(let x), .bv(let y)) where x.count == y.count:
                    for i in 0 ..< x.count where x[i] == aig.not(y[i]) {
                        return true
                    }
                    return false
                default:
                    return false
            }
        }

        func scalarIte(
            _ cond: SATLiteral,
            _ t: ScalarValue,
            _ e: ScalarValue,
            blaster: inout BitBlaster,
            budget: inout Budget
        ) throws(SATError) -> ScalarValue {
            if t == e || cond == blaster.aig.trueLit { return t }
            if cond == blaster.aig.falseLit { return e }
            switch (t, e) {
                case (.bool(let a), .bool(let b)):
                    return .bool(try blaster.aig.ite(cond, a, b, budget: &budget))
                case (.bv(let a), .bv(let b)):
                    return .bv(try blaster.bvIte(cond, a, b, budget: &budget))
                default:
                    throw .typeError("scalar sort mismatch in ite")
            }
        }

        /// Strictly iterative, memoized lazy read over the functional array DAG (ADR-0003).
        /// Constant-index fast-path resolves `select(store(a, k, v), j)` in 0 AIG nodes when `k == j` or `k != j`!
        mutating func select(
            _ arr: ArrayState,
            at idx: ScalarValue,
            blaster: inout BitBlaster,
            budget: inout Budget
        ) throws(SATError) -> ScalarValue {
            enum Frame {
                case visit(Int)
                case finishCopy(nodeID: Int, from: Int)
                case finishStore(nodeID: Int, parent: Int, sIdx: ScalarValue, sVal: ScalarValue)
                case finishIte(nodeID: Int, cond: SATLiteral, thenNode: Int, elseNode: Int)
            }
            var memo: [Int: ScalarValue] = [:]
            var stack: [Frame] = [.visit(arr.nodeID)]
            while let frame = stack.popLast() {
                switch frame {
                    case .visit(let nid):
                        if memo[nid] != nil { continue }
                        switch arrayNodes[nid] {
                            case .const(let def):
                                memo[nid] = def
                            case .base(let baseID):
                                memo[nid] = try selectBase(
                                    baseID: baseID,
                                    elementSort: arr.elementSort,
                                    at: idx,
                                    blaster: &blaster,
                                    budget: &budget
                                )
                            case .store(let parent, let sIdx, let sVal):
                                if idx == sIdx {
                                    memo[nid] = sVal
                                } else {
                                    stack.append(.finishStore(nodeID: nid, parent: parent, sIdx: sIdx, sVal: sVal))
                                    stack.append(.visit(parent))
                                }
                            case .ite(let cond, let tNode, let eNode):
                                let trivialNode =
                                    (tNode == eNode || cond == blaster.aig.trueLit)
                                    ? tNode : (cond == blaster.aig.falseLit ? eNode : -1)
                                if trivialNode >= 0 {
                                    stack.append(.finishCopy(nodeID: nid, from: trivialNode))
                                    stack.append(.visit(trivialNode))
                                } else {
                                    stack.append(.finishIte(nodeID: nid, cond: cond, thenNode: tNode, elseNode: eNode))
                                    stack.append(.visit(eNode))
                                    stack.append(.visit(tNode))
                                }
                        }
                    case .finishCopy(let nid, let from):
                        memo[nid] = memo[from]
                    case .finishStore(let nid, let parent, let sIdx, let sVal):
                        guard let pVal = memo[parent] else { throw .typeError("array select stack error") }
                        if definitelyDistinct(idx, sIdx, aig: blaster.aig) {
                            memo[nid] = pVal
                        } else {
                            let hit = try scalarEq(idx, sIdx, blaster: &blaster, budget: &budget)
                            memo[nid] = try scalarIte(hit, sVal, pVal, blaster: &blaster, budget: &budget)
                        }
                    case .finishIte(let nid, let cond, let tNode, let eNode):
                        guard let tv = memo[tNode], let ev = memo[eNode] else {
                            throw .typeError("array ite select stack error")
                        }
                        memo[nid] = try scalarIte(cond, tv, ev, blaster: &blaster, budget: &budget)
                }
            }
            guard let res = memo[arr.nodeID] else { throw .typeError("empty array select result") }
            return res
        }

        private mutating func selectBase(
            baseID: Int,
            elementSort: SMTSort.ScalarSort,
            at idx: ScalarValue,
            blaster: inout BitBlaster,
            budget: inout Budget
        ) throws(SATError) -> ScalarValue {
            let prevReads = arrayReads[baseID] ?? []
            for (prevIdx, prevVal) in prevReads where prevIdx == idx {
                return prevVal
            }
            let fresh = try freshScalar(elementSort, blaster: &blaster, budget: &budget)
            for (prevIdx, prevVal) in prevReads {
                if definitelyDistinct(idx, prevIdx, aig: blaster.aig) { continue }
                let idxEq = try scalarEq(idx, prevIdx, blaster: &blaster, budget: &budget)
                let valEq = try scalarEq(fresh, prevVal, blaster: &blaster, budget: &budget)
                blaster.aig.assertTrue(try blaster.aig.implies(idxEq, valEq, budget: &budget))
            }
            arrayReads[baseID, default: []].append((idx, fresh))
            return fresh
        }

        /// Evaluates `(store arr idx val)` in O(1) time and 0 AIG nodes!
        mutating func store(_ arr: ArrayState, at idx: ScalarValue, value: ScalarValue) -> ArrayState {
            let nid = arrayNodes.count
            arrayNodes.append(.store(parent: arr.nodeID, index: idx, value: value))
            return ArrayState(nodeID: nid, indexSort: arr.indexSort, elementSort: arr.elementSort)
        }

        /// Evaluates `(ite cond thenArr elseArr)` lazily in O(1) time and 0 AIG nodes!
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
            if thenArr.nodeID == elseArr.nodeID || cond == blaster.aig.trueLit { return thenArr }
            if cond == blaster.aig.falseLit { return elseArr }
            let nid = arrayNodes.count
            arrayNodes.append(.ite(cond: cond, thenNode: thenArr.nodeID, elseNode: elseArr.nodeID))
            return ArrayState(nodeID: nid, indexSort: thenArr.indexSort, elementSort: thenArr.elementSort)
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
            if a.nodeID == b.nodeID { return blaster.aig.trueLit }
            var indices: [ScalarValue] = [try freshScalar(a.indexSort, blaster: &blaster, budget: &budget)]
            collectArrayIndices(root: a.nodeID, into: &indices)
            collectArrayIndices(root: b.nodeID, into: &indices)
            var eqLits: [SATLiteral] = []
            for idx in indices {
                let va = try select(a, at: idx, blaster: &blaster, budget: &budget)
                let vb = try select(b, at: idx, blaster: &blaster, budget: &budget)
                eqLits.append(try scalarEq(va, vb, blaster: &blaster, budget: &budget))
            }
            return try blaster.aig.andAll(eqLits, budget: &budget)
        }

        private func collectArrayIndices(root: Int, into indices: inout [ScalarValue]) {
            var visited: Set<Int> = []
            var stack: [Int] = [root]
            while let nid = stack.popLast() {
                guard visited.insert(nid).inserted else { continue }
                switch arrayNodes[nid] {
                    case .base(let baseID):
                        for r in arrayReads[baseID] ?? [] { indices.append(r.index) }
                    case .const:
                        break
                    case .store(let parent, let sIdx, _):
                        indices.append(sIdx)
                        stack.append(parent)
                    case .ite(_, let t, let e):
                        stack.append(t)
                        stack.append(e)
                }
            }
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
    }
}
