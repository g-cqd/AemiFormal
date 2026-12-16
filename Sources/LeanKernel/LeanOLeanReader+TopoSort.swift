internal import FormalSupport

extension LeanOLeanReader {
    /// Topologically sorts a single `.olean` module's declarations (which Lean serializes in
    /// `HashMap` bucket order rather than admission order) using Kahn's algorithm over atomic
    /// inductive blocks. Any cyclic declarations are appended last so F04 visibility checking
    /// still rejects self-references and mutual definition cycles!
    // swiftlint:disable:next cyclomatic_complexity function_body_length
    static func topologicallyOrderModuleDecls(
        _ items: [(decl: LeanDeclaration, isUnsafe: Bool)],
        inductiveAll: [LeanExactName: [String]],
        in env: LeanEnvironment,
        budget: inout Budget
    ) throws(LeanError) -> [(decl: LeanDeclaration, isUnsafe: Bool)] {
        guard items.count > 1 else { return items }

        // Group each inductive with its constructors and recursors into one atomic block key
        // (inductive first, then constructors, then recursors).
        var blockKeyOf: [LeanExactName: LeanExactName] = [:]
        blockKeyOf.reserveCapacity(items.count)
        for item in items {
            switch item.decl {
                case .inductive(let info):
                    blockKeyOf[LeanExactName(info.name)] = blockKey(of: info.name, inductiveAll: inductiveAll)
                case .constructor(let info):
                    blockKeyOf[LeanExactName(info.name)] = blockKey(of: info.inductiveName, inductiveAll: inductiveAll)
                case .recursor(let info):
                    blockKeyOf[LeanExactName(info.name)] = blockKey(of: info.inductiveName, inductiveAll: inductiveAll)
                default: blockKeyOf[LeanExactName(item.decl.name)] = LeanExactName(item.decl.name)
            }
        }
        var blockIndices: [LeanExactName: [Int]] = [:]
        var blockOrder: [LeanExactName] = []
        for (i, item) in items.enumerated() {
            let k = blockKeyOf[LeanExactName(item.decl.name)] ?? LeanExactName(item.decl.name)
            if blockIndices[k] == nil { blockOrder.append(k) }
            blockIndices[k, default: []].append(i)
        }
        var blockID: [LeanExactName: Int] = [:]
        blockID.reserveCapacity(blockOrder.count)
        for (bi, k) in blockOrder.enumerated() { blockID[k] = bi }

        var dependents = [[Int]](repeating: [], count: blockOrder.count)
        var indegree = [Int](repeating: 0, count: blockOrder.count)
        var seenEdges: Set<UInt64> = []
        var stack: [Int] = []
        var visited: Set<Int> = []

        for (bi, k) in blockOrder.enumerated() {
            guard let members = blockIndices[k] else { continue }
            for idx in members {
                let decl = items[idx].decl
                let roots = declExprRoots(decl)
                stack.removeAll(keepingCapacity: true)
                visited.removeAll(keepingCapacity: true)
                stack.append(contentsOf: roots)
                while let eid = stack.popLast() {
                    if !visited.insert(eid).inserted { continue }
                    do { try budget.consumeSteps(operation: "LeanOLeanReader.topoSort") } catch { throw .limit(error) }
                    switch try env.expr(eid) {
                        case .const(let refName, _):
                            if let depKey = blockKeyOf[LeanExactName(refName)], let depBI = blockID[depKey], depBI != bi
                            {
                                let edge = (UInt64(depBI) << 32) | UInt64(bi)
                                if seenEdges.insert(edge).inserted {
                                    dependents[depBI].append(bi)
                                    indegree[bi] += 1
                                }
                            }
                        case .proj(let typeName, _, let inner):
                            if let depKey = blockKeyOf[LeanExactName(typeName)], let depBI = blockID[depKey],
                                depBI != bi
                            {
                                let edge = (UInt64(depBI) << 32) | UInt64(bi)
                                if seenEdges.insert(edge).inserted {
                                    dependents[depBI].append(bi)
                                    indegree[bi] += 1
                                }
                            }
                            stack.append(inner)
                        case .app(let fn, let arg):
                            stack.append(fn)
                            stack.append(arg)
                        case .lam(_, let dom, let body, _), .forallE(_, let dom, let body, _):
                            stack.append(dom)
                            stack.append(body)
                        case .letE(_, let ty, let val, let body):
                            stack.append(ty)
                            stack.append(val)
                            stack.append(body)
                        case .bvar, .fvar, .sort, .litNat, .litStr:
                            break
                    }
                }
            }
        }

        var queue: [Int] = []
        queue.reserveCapacity(blockOrder.count)
        for bi in 0 ..< blockOrder.count where indegree[bi] == 0 { queue.append(bi) }
        var head = 0
        var orderedBlocks: [Int] = []
        orderedBlocks.reserveCapacity(blockOrder.count)
        var emitted = [Bool](repeating: false, count: blockOrder.count)
        while head < queue.count {
            let bi = queue[head]
            head += 1
            emitted[bi] = true
            orderedBlocks.append(bi)
            for next in dependents[bi] {
                indegree[next] -= 1
                if indegree[next] == 0 { queue.append(next) }
            }
        }
        // Any remaining blocks are cyclic; append in original order so F04 rejects them deterministically.
        for bi in 0 ..< blockOrder.count where !emitted[bi] {
            orderedBlocks.append(bi)
        }

        var result: [(decl: LeanDeclaration, isUnsafe: Bool)] = []
        result.reserveCapacity(items.count)
        for bi in orderedBlocks {
            guard let members = blockIndices[blockOrder[bi]] else { continue }
            let sortedMembers = members.sorted { declKindRank(items[$0].decl) < declKindRank(items[$1].decl) }
            for idx in sortedMembers { result.append(items[idx]) }
        }
        return result
    }

    /// Block key of an inductive: the first member of its mutual `all` list (so every member, constructor and
    /// recursor of one mutual block collapses into a single atomic block), else the inductive itself.
    static func blockKey(of inductive: String, inductiveAll: [LeanExactName: [String]]) -> LeanExactName {
        if let first = inductiveAll[LeanExactName(inductive)]?.first { return LeanExactName(first) }
        return LeanExactName(inductive)
    }

    private static func declKindRank(_ decl: LeanDeclaration) -> Int {
        switch decl {
            case .inductive: return 0
            case .constructor: return 1
            case .recursor: return 2
            default: return 3
        }
    }

    private static func declExprRoots(_ decl: LeanDeclaration) -> [Int] {
        switch decl {
            case .axiom(_, _, let ty), .quotient(_, _, let ty):
                return [ty]
            case .definition(_, _, let ty, let val), .theorem(_, _, let ty, let val), .opaque(_, _, let ty, let val):
                return [ty, val]
            case .inductive(let info):
                return [info.type]
            case .constructor(let info):
                return [info.type]
            case .recursor(let info):
                return [info.type] + Array(info.exactRules.values)
        }
    }
}
