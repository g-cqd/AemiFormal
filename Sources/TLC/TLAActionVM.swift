internal import FormalKernels
internal import FormalSupport
public import TLACore

/// Zero-dictionary, zero-String-hashing successor generator executing ``TLACompiledAction``
/// directly on dense `[TLAValue]` slot arrays (Roadmap 0009).
public enum TLAActionVM {
    /// Appends every successor dense slot array of `currentSlots` under `action` into `out`.
    public static func nextSlots(
        from currentSlots: [TLAValue],
        action: TLACompiledAction,
        vm: inout TLABytecodeVM,
        into out: inout [[TLAValue]]
    ) throws(TLAError) {
        out.removeAll(keepingCapacity: true)
        let varCount = action.variableNames.count

        for steps in action.disjuncts {
            var next = currentSlots
            var extraBranches: [[TLAValue]]?
            var alive = true

            for step in steps {
                switch step {
                    case .guardExpr(let prog):
                        guard case .bool(let ok) = try vm.evaluateDense(prog, slots: currentSlots) else {
                            throw .evalError("action guard did not evaluate to Bool")
                        }
                        if !ok { alive = false }
                    case .assignEq(let slot, let prog):
                        let val = try vm.evaluateDense(prog, slots: currentSlots)
                        if var branches = extraBranches {
                            for b in 0 ..< branches.count { branches[b][slot] = val }
                            extraBranches = branches
                        } else {
                            next[slot] = val
                        }
                    case .assignIn(let slot, let setProg):
                        guard case .set(let elems) = try vm.evaluateDense(setProg, slots: currentSlots) else {
                            throw .evalError("\\in assignment RHS must evaluate to a set")
                        }
                        alive = applyAssignIn(slot: slot, elems: elems, next: &next, extraBranches: &extraBranches)
                    case .unchanged:
                        break
                }
                if !alive { break }
            }
            guard alive else { continue }
            if let branches = extraBranches {
                for b in branches where b.count == varCount && !out.contains(b) { out.append(b) }
            } else if next.count == varCount && !out.contains(next) {
                out.append(next)
            }
        }
    }

    private static func applyAssignIn(
        slot: Int,
        elems: [TLAValue],
        next: inout [TLAValue],
        extraBranches: inout [[TLAValue]]?
    ) -> Bool {
        if elems.isEmpty { return false }
        if elems.count == 1 {
            let v = elems[0]
            if var branches = extraBranches {
                for b in 0 ..< branches.count { branches[b][slot] = v }
                extraBranches = branches
            } else {
                next[slot] = v
            }
            return true
        }
        let bases = extraBranches ?? [next]
        var expanded: [[TLAValue]] = []
        expanded.reserveCapacity(bases.count * elems.count)
        for base in bases {
            for v in elems {
                var copy = base
                copy[slot] = v
                expanded.append(copy)
            }
        }
        extraBranches = expanded
        return true
    }
}
