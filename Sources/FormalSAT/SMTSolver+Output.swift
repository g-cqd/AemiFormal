internal import FormalSupport

extension SMTSolver {
    enum BitValue {
        case bool(SATLiteral)
        case bv([SATLiteral])
        case array(ArrayState)

        var asScalar: ScalarValue? {
            switch self {
                case .bool(let l): return .bool(l)
                case .bv(let b): return .bv(b)
                case .array: return nil
            }
        }

        func matches(_ sort: SMTSort) -> Bool {
            switch (self, sort) {
                case (.bool, .bool): return true
                case (.bv(let bits), .bitVec(let w)): return bits.count == w
                case (.array(let arr), .array(let idx, let elem)):
                    return arr.indexSort == idx && arr.elementSort == elem
                default: return false
            }
        }
    }

    struct ScopeFrame {
        var constNames: [String] = []
        var funNames: [String] = []
        var defNames: [String] = []
        var assertions: [Int] = []
    }

    struct ActiveState {
        var declared: [String: SMTSort] = [:]
        var ufDecls: [String: FuncDecl] = [:]
        var ufDefs: [String: FuncDef] = [:]
        var assertions: [Int] = []
    }

    static func expectBool(_ args: [BitValue], at idx: Int, op: String) throws(SATError) -> SATLiteral {
        guard idx < args.count, case .bool(let l) = args[idx] else { throw .typeError("`\(op)` expected Bool") }
        return l
    }

    static func expectBV(_ args: [BitValue], at idx: Int, op: String) throws(SATError) -> [SATLiteral] {
        guard idx < args.count, case .bv(let bits) = args[idx] else { throw .typeError("`\(op)` expected BitVec") }
        return bits
    }
    static func buildStateCheckOutput(
        solveRes: SATResult,
        sortedDecls: [(key: String, value: SMTSort)],
        evalCtx: EvalContext,
        recordProof: Bool
    ) throws(SATError) -> StateCheckOutput {
        switch solveRes {
            case .sat(let satModel):
                var values: [String: SMTModelValue] = [:]
                for (name, sort) in sortedDecls {
                    guard let val = evalCtx.env[name] else { continue }
                    switch (sort, val) {
                        case (.bool, .bool(let lit)):
                            let raw = satModel[lit.variable]
                            values[name] = .bool(lit.isNegated ? !raw : raw)
                        case (.bitVec, .bv(let bits)):
                            let bools = bits.map { lit -> Bool in
                                let raw = satModel[lit.variable]
                                return lit.isNegated ? !raw : raw
                            }
                            values[name] = .bv(bools)
                        default:
                            break
                    }
                }
                return StateCheckOutput(result: .sat, model: values, sortedDecls: sortedDecls, certificate: nil)
            case .unsat(let rupProof):
                let cert: SMTProofCertificate?
                if recordProof {
                    let orig = evalCtx.blaster.aig.solver.originalClauses
                    let ok = RUPChecker.verify(originalClauses: orig, proof: rupProof)
                    guard ok else {
                        throw .proofVerificationFailed(
                            "RUPChecker rejected UNSAT proof (\(orig.count) clauses, \(rupProof.count) proof steps)"
                        )
                    }
                    cert = SMTProofCertificate(
                        originalClauseCount: orig.count,
                        proofStepCount: rupProof.count,
                        verifiedByRUP: true,
                        rupProof: rupProof
                    )
                } else {
                    cert = nil
                }
                return StateCheckOutput(result: .unsat, model: [:], sortedDecls: sortedDecls, certificate: cert)
        }
    }

    static func formatModel(
        sortedDecls: [(key: String, value: SMTSort)],
        values: [String: SMTModelValue]
    ) -> String {
        var lines = ["("]
        for (name, sort) in sortedDecls {
            guard let val = values[name] else { continue }
            switch (sort, val) {
                case (.bool, .bool):
                    lines.append("  (define-fun |\(name)| () Bool \(val.smtLiteral))")
                case (.bitVec(let w), .bv):
                    lines.append("  (define-fun |\(name)| () (_ BitVec \(w)) \(val.smtLiteral))")
                default:
                    break
            }
        }
        lines.append(")")
        return lines.joined(separator: "\n")
    }

    static func registerDefineFun(
        name: String,
        def: FuncDef,
        terms: [SMTTerm],
        state: inout ActiveState,
        budget: inout Budget
    ) throws(SATError) {
        try ensureFreshDeclaration(name, in: state)
        var paramLocals: [String: SMTSort] = [:]
        for p in def.params {
            guard paramLocals[p.name] == nil else {
                throw .parseError("duplicate define-fun parameter `\(p.name)`")
            }
            paramLocals[p.name] = p.sort
        }
        let bodySort = try inferSort(
            term: def.body,
            terms: terms,
            state: state,
            initialLocals: paramLocals,
            budget: &budget
        )
        guard bodySort == def.result else { throw .typeError("define-fun `\(name)` body sort mismatch") }
        state.ufDefs[name] = def
    }
}
