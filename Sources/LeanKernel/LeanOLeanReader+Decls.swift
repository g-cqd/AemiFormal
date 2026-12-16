public import FormalSupport

extension LeanOLeanReader {
    /// Decodes all `ConstantInfo` declarations from `ModuleData.constants` into `env`.
    /// Returns the number of declarations loaded from this `.olean` file.
    @discardableResult
    public func loadInto(environment env: inout LeanEnvironment, budget: inout Budget) throws(LeanError) -> Int {
        let root = try readCtor(at: header.rootOffset, budget: &budget)
        guard root.tag == 0, root.fields.count >= 3, case .object(let constsArrOff) = root.fields[2] else {
            throw .parseError(line: 0, message: "unexpected ModuleData.constants field")
        }
        let entries = try readArray(at: constsArrOff, budget: &budget)
        var state = DecodeState(env: env)
        var decoded: [(decl: LeanDeclaration, isUnsafe: Bool)] = []
        decoded.reserveCapacity(entries.count)

        for entry in entries {
            guard case .object(let infoOff) = entry else {
                throw .parseError(line: 0, message: "unexpected scalar in ModuleData.constants")
            }
            let (decl, isUnsafeOrPartial) = try decodeConstantInfo(at: infoOff, state: &state, budget: &budget)
            decoded.append((decl, isUnsafeOrPartial))
        }
        // `.olean` `ModuleData.constants` is stored in Lean's `HashMap` bucket order rather than
        // declaration admission order. Sort this module's newly loaded declarations topologically
        // (treating mutual inductive blocks as atomic groups) while preserving strict F04 rejection
        // of any self-reference or dependency cycle!
        let ordered = try Self.topologicallyOrderModuleDecls(
            decoded,
            inductiveAll: state.inductiveAll,
            in: state.env,
            budget: &budget
        )
        Self.registerBlocks(ordered, state: &state)
        for item in ordered {
            try state.env.add(item.decl, allowDuplicate: true)
            if item.isUnsafe { state.env.markUnsafe(item.decl.name) }
        }
        env = state.env
        return ordered.count
    }

    /// Loads this `.olean` module into a fresh `LeanEnvironment`.
    public func loadEnvironment(budget: inout Budget) throws(LeanError) -> LeanEnvironment {
        var env = LeanEnvironment()
        try loadInto(environment: &env, budget: &budget)
        return env
    }

    private struct DecodedBase {
        let name: String
        let levelParams: [String]
        let type: Int
    }

    private func decodeConstantInfo(
        at offset: Int,
        state: inout DecodeState,
        budget: inout Budget
    ) throws(LeanError) -> (decl: LeanDeclaration, isUnsafeOrPartial: Bool) {
        let wrapper = try readCtor(at: offset, budget: &budget)
        guard wrapper.fields.count >= 1, case .object(let valOff) = wrapper.fields[0] else {
            throw .parseError(line: 0, message: "malformed ConstantInfo wrapper at \(offset)")
        }
        let val = try readCtor(at: valOff, budget: &budget)
        guard val.fields.count >= 1 else {
            throw .parseError(line: 0, message: "ConstantInfo payload missing ConstantVal at \(valOff)")
        }
        let base = try decodeConstantVal(val.fields[0], state: &state, budget: &budget)

        switch wrapper.tag {
            case 0:
                let isUnsafe = val.scalarBytes.first.map { $0 != 0 } ?? false
                return (.axiom(name: base.name, levelParams: base.levelParams, type: base.type), isUnsafe)
            case 1, 2, 3:
                guard val.fields.count >= 2 else {
                    throw .parseError(line: 0, message: "ConstantInfo tag \(wrapper.tag) missing value at \(valOff)")
                }
                let valueID = try decodeExpr(val.fields[1], state: &state, budget: &budget)
                if wrapper.tag == 1 {
                    let safety = val.scalarBytes.first ?? 1
                    if val.fields.count >= 3 {
                        state.env.definitionHeights[base.name] = decodeHints(val.fields[2], budget: &budget)
                    }
                    return (
                        .definition(name: base.name, levelParams: base.levelParams, type: base.type, value: valueID),
                        safety != 1
                    )
                }
                if wrapper.tag == 2 {
                    return (
                        .theorem(name: base.name, levelParams: base.levelParams, type: base.type, value: valueID), false
                    )
                }
                let isUnsafe = val.scalarBytes.first.map { $0 != 0 } ?? false
                return (
                    .opaque(name: base.name, levelParams: base.levelParams, type: base.type, value: valueID), isUnsafe
                )
            case 4:
                return (.quotient(name: base.name, levelParams: base.levelParams, type: base.type), false)
            case 5:
                let isUnsafe = val.scalarBytes.count > 1 && val.scalarBytes[1] != 0
                if val.fields.count >= 4 {
                    state.inductiveAll[LeanExactName(base.name)] = try decodeNameList(val.fields[3], budget: &budget)
                }
                return (try decodeInductiveVal(val, base: base, budget: &budget), isUnsafe)
            case 6:
                let isUnsafe = val.scalarBytes.first.map { $0 != 0 } ?? false
                return (try decodeConstructorVal(val, base: base, budget: &budget), isUnsafe)
            case 7:
                let isUnsafe = val.scalarBytes.count > 1 && val.scalarBytes[1] != 0
                return (try decodeRecursorVal(val, base: base, state: &state, budget: &budget), isUnsafe)
            default:
                throw .parseError(line: 0, message: "unsupported ConstantInfo tag \(wrapper.tag) at \(offset)")
        }
    }

    private func decodeConstantVal(
        _ value: Value,
        state: inout DecodeState,
        budget: inout Budget
    ) throws(LeanError) -> DecodedBase {
        guard case .object(let off) = value else {
            throw .parseError(line: 0, message: "unexpected scalar for ConstantVal")
        }
        let ctor = try readCtor(at: off, budget: &budget)
        guard ctor.fields.count >= 3 else {
            throw .parseError(line: 0, message: "malformed ConstantVal at \(off)")
        }
        let name = try readName(ctor.fields[0], budget: &budget)
        let params = try decodeNameList(ctor.fields[1], budget: &budget)
        let typeID = try decodeExpr(ctor.fields[2], state: &state, budget: &budget)
        return DecodedBase(name: name, levelParams: params, type: typeID)
    }

    private func decodeInductiveVal(_ val: CtorObject, base: DecodedBase, budget: inout Budget) throws(LeanError)
        -> LeanDeclaration
    {
        guard val.fields.count >= 5 else {
            throw .parseError(line: 0, message: "malformed InductiveVal for `\(base.name)`")
        }
        return .inductive(
            .init(
                name: base.name,
                levelParams: base.levelParams,
                type: base.type,
                numParams: try readSmallNat(val.fields[1], budget: &budget),
                numIndices: try readSmallNat(val.fields[2], budget: &budget),
                constructors: try decodeNameList(val.fields[4], budget: &budget)
            )
        )
    }

    private func decodeConstructorVal(_ val: CtorObject, base: DecodedBase, budget: inout Budget) throws(LeanError)
        -> LeanDeclaration
    {
        guard val.fields.count >= 5 else {
            throw .parseError(line: 0, message: "malformed ConstructorVal for `\(base.name)`")
        }
        return .constructor(
            .init(
                name: base.name,
                inductiveName: try readName(val.fields[1], budget: &budget),
                levelParams: base.levelParams,
                type: base.type,
                numParams: try readSmallNat(val.fields[3], budget: &budget),
                numFields: try readSmallNat(val.fields[4], budget: &budget),
                ctorIndex: try readSmallNat(val.fields[2], budget: &budget)
            )
        )
    }

    private func decodeRecursorVal(
        _ val: CtorObject,
        base: DecodedBase,
        state: inout DecodeState,
        budget: inout Budget
    ) throws(LeanError) -> LeanDeclaration {
        guard val.fields.count >= 7 else {
            throw .parseError(line: 0, message: "malformed RecursorVal for `\(base.name)`")
        }
        let allNames = try decodeNameList(val.fields[1], budget: &budget)
        var rules: [(ctor: String, rhs: Int)] = []
        for rv in try readList(val.fields[6], budget: &budget) {
            guard case .object(let rOff) = rv else { continue }
            let rCtor = try readCtor(at: rOff, budget: &budget)
            guard rCtor.fields.count >= 3 else {
                throw .parseError(line: 0, message: "malformed RecursorRule at \(rOff)")
            }
            let ctorName = try readName(rCtor.fields[0], budget: &budget)
            if rules.contains(where: { leanExactStringEquals($0.ctor, ctorName) }) {
                throw .parseError(line: 0, message: "duplicate recursor rule for constructor `\(ctorName)`")
            }
            rules.append((ctorName, try decodeExpr(rCtor.fields[2], state: &state, budget: &budget)))
        }
        return .recursor(
            .init(
                name: base.name,
                inductiveName: Self.recursorInductiveName(base.name) ?? allNames.first ?? base.name,
                levelParams: base.levelParams,
                type: base.type,
                numParams: try readSmallNat(val.fields[2], budget: &budget),
                numMotives: try readSmallNat(val.fields[4], budget: &budget),
                numMinors: try readSmallNat(val.fields[5], budget: &budget),
                numIndices: try readSmallNat(val.fields[3], budget: &budget),
                isK: val.scalarBytes.first.map { $0 != 0 } ?? false,
                ruleList: rules
            )
        )
    }

    private func decodeNameList(_ value: Value, budget: inout Budget) throws(LeanError) -> [String] {
        var out: [String] = []
        for elem in try readList(value, budget: &budget) { out.append(try readName(elem, budget: &budget)) }
        return out
    }

    private func readSmallNat(_ value: Value, budget: inout Budget) throws(LeanError) -> Int {
        let nat = try readNat(value, budget: &budget)
        guard let u64 = nat.uint64Value, let intVal = Int(exactly: u64) else {
            throw .parseError(line: 0, message: "Nat field exceeds Int range")
        }
        return intVal
    }

    private func decodeHints(_ value: Value, budget: inout Budget) -> Int32 {
        switch value {
            case .scalar(0): return 0  // ReducibilityHints.opaque
            case .scalar(1): return Int32.max  // ReducibilityHints.abbrev
            case .object(let off):
                guard let ctor = try? readCtor(at: off, budget: &budget), ctor.tag == 2, ctor.scalarBytes.count >= 4
                else { return 1 }
                let h =
                    UInt32(ctor.scalarBytes[0]) | (UInt32(ctor.scalarBytes[1]) << 8)
                    | (UInt32(ctor.scalarBytes[2]) << 16) | (UInt32(ctor.scalarBytes[3]) << 24)
                return Int32(clamping: max(1, h))
            default: return 1
        }
    }
}
