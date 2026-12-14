internal import FormalSupport

extension SMTLibParser.ScriptBuilder {
    mutating func parseNullaryCommand(_ cmd: String, _ items: [SMTLibParser.SExpr]) throws(SATError) {
        guard items.count == 1 else { throw .parseError("invalid \(cmd) command") }
        switch cmd {
            case "check-sat": script.commands.append(.checkSat)
            case "get-model": script.commands.append(.getModel)
            case "exit": didExit = true
            default: break
        }
    }

    func parseNamedPairs(_ exprs: [SMTLibParser.SExpr], context: String) throws(SATError) -> [(
        String, SMTLibParser.SExpr
    )] {
        var pairs: [(String, SMTLibParser.SExpr)] = []
        pairs.reserveCapacity(exprs.count)
        for entry in exprs {
            guard case .list(let pair) = entry, pair.count == 2, let name = pair[0].symbolName else {
                throw .parseError("invalid \(context)")
            }
            pairs.append((name, pair[1]))
        }
        return pairs
    }

    func parseOperatorHead(_ head: SMTLibParser.SExpr) throws(SATError) -> (String, [Int]) {
        switch head {
            case .atom(let op), .quotedSymbol(let op): return (op, [])
            case .list(let parts) where parts.count >= 3:
                if parts.count == 3, case .atom("as") = parts[0], case .atom("const") = parts[1] {
                    guard case .array(let idxSort, let elemSort) = try parseSort(parts[2]) else {
                        throw .parseError("`as const` requires an (Array Index Element) sort")
                    }
                    return ("const_array", [encodeScalarSortCode(idxSort), encodeScalarSortCode(elemSort)])
                }
                guard case .atom("_") = parts[0], case .atom(let op) = parts[1] else {
                    throw .parseError("invalid indexed operator")
                }
                var indices: [Int] = []
                for p in parts.dropFirst(2) {
                    guard case .atom(let s) = p, s.utf8.allSatisfy({ $0 >= 0x30 && $0 <= 0x39 }),
                        let idx = Int(s), idx >= 0
                    else {
                        throw .parseError("invalid non-negative integer operator index")
                    }
                    indices.append(idx)
                }
                return (op, indices)
            default:
                throw .parseError("invalid term operator head")
        }
    }

    private func encodeScalarSortCode(_ sort: SMTSort.ScalarSort) -> Int {
        if case .bitVec(let w) = sort { return w }
        return 0
    }

    mutating func parseAtomTerm(_ s: String) throws(SATError) -> Int {
        if s == "true" { return try intern(.boolLit(true)) }
        if s == "false" { return try intern(.boolLit(false)) }
        if s.hasPrefix("#x") {
            return try intern(.bvLit(try SMTLibParser.decodeHexBits(String(s.dropFirst(2)), budget: &budget)))
        }
        if s.hasPrefix("#b") {
            return try intern(.bvLit(try SMTLibParser.decodeBinBits(String(s.dropFirst(2)), budget: &budget)))
        }
        return try intern(.symbol(s))
    }

    mutating func parseIndexedConstant(_ items: [SMTLibParser.SExpr]) throws(SATError) -> Int {
        guard items.count == 3, case .atom(let bvTok) = items[1], bvTok.hasPrefix("bv"),
            case .atom(let wTok) = items[2], wTok.utf8.allSatisfy({ $0 >= 0x30 && $0 <= 0x39 }),
            let width = Int(wTok), width > 0
        else { throw .parseError("invalid indexed constant") }
        return try intern(
            .bvLit(try SMTLibParser.decodeDecimalBits(String(bvTok.dropFirst(2)), width: width, budget: &budget))
        )
    }
}
