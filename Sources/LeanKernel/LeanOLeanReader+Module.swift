public import FormalSupport

extension LeanOLeanReader {
    /// Inspects the root `Lean.ModuleData` object (imports, constant names, counts, and header metadata).
    public func inspectModule(budget: inout Budget) throws(LeanError) -> ModuleSummary {
        let root = try readCtor(at: header.rootOffset, budget: &budget)
        guard root.tag == 0, root.fields.count >= 5 else {
            throw .parseError(
                line: 0,
                message: "unexpected root ModuleData layout (tag \(root.tag), fields \(root.fields.count))"
            )
        }
        let isModule = root.scalarBytes.first.map { $0 != 0 } ?? false
        let imports = try decodeImportArray(root.fields[0], budget: &budget)
        let constNames = try decodeNameArray(root.fields[1], budget: &budget)
        let constantCount = try readArrayCount(root.fields[2], budget: &budget)
        let extraConstCount = try readArrayCount(root.fields[3], budget: &budget)
        let extensionEntryCount = try readArrayCount(root.fields[4], budget: &budget)

        return ModuleSummary(
            header: header,
            isModule: isModule,
            imports: imports,
            constNames: constNames,
            constantCount: constantCount,
            extraConstCount: extraConstCount,
            extensionEntryCount: extensionEntryCount
        )
    }

    /// Iteratively decodes a `Lean.Name` value (scalar `0` = anonymous, tag `1` = str, tag `2` = num).
    public func readName(_ value: Value, budget: inout Budget) throws(LeanError) -> String {
        var parts: [String] = []
        var cur = value
        while true {
            do {
                try budget.consumeSteps(operation: "LeanOLeanReader.readName")
                try budget.checkDepth(parts.count, operation: "LeanOLeanReader.readName")
            } catch { throw .limit(error) }
            switch cur {
                case .scalar(0):
                    return parts.reversed().joined(separator: ".")
                case .scalar(let s):
                    throw .parseError(line: 0, message: "unexpected scalar \(s) while decoding Lean.Name")
                case .object(let off):
                    let ctor = try readCtor(at: off, budget: &budget)
                    guard ctor.fields.count >= 2 else {
                        throw .parseError(line: 0, message: "malformed Lean.Name constructor at \(off)")
                    }
                    if ctor.tag == 1, case .object(let strOff) = ctor.fields[1] {
                        parts.append(try readString(at: strOff, budget: &budget))
                    } else if ctor.tag == 2, case .scalar(let n) = ctor.fields[1] {
                        parts.append("\(n)")
                    } else {
                        throw .parseError(line: 0, message: "unsupported Lean.Name tag \(ctor.tag) at \(off)")
                    }
                    cur = ctor.fields[0]
            }
        }
    }

    private func decodeImportArray(_ value: Value, budget: inout Budget) throws(LeanError) -> [String] {
        guard case .object(let arrOff) = value else { return [] }
        let elems = try readArray(at: arrOff, budget: &budget)
        var out: [String] = []
        out.reserveCapacity(elems.count)
        for elem in elems {
            guard case .object(let impOff) = elem else { continue }
            let imp = try readCtor(at: impOff, budget: &budget)
            if let modNameVal = imp.fields.first {
                out.append(try readName(modNameVal, budget: &budget))
            }
        }
        return out
    }

    private func decodeNameArray(_ value: Value, budget: inout Budget) throws(LeanError) -> [String] {
        guard case .object(let arrOff) = value else { return [] }
        let elems = try readArray(at: arrOff, budget: &budget)
        var out: [String] = []
        out.reserveCapacity(elems.count)
        for elem in elems { out.append(try readName(elem, budget: &budget)) }
        return out
    }

    private func readArrayCount(_ value: Value, budget: inout Budget) throws(LeanError) -> Int {
        guard case .object(let arrOff) = value else { return 0 }
        return try readArray(at: arrOff, budget: &budget).count
    }
}
