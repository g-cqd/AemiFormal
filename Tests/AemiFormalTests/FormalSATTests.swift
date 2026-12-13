import FormalSAT
import FormalSupport
import Foundation
import Testing

@Suite("FormalSAT — CDCL SAT Solver, RUP Proofs & QF_BV SMT-LIB2 (Roadmap 0026)")
struct FormalSATTests {
    @Test("CDCL solves satisfiable 3-SAT and model satisfies every clause")
    func cdclSatisfiable() throws {
        var solver = CDCLSolver()
        let x0 = SATLiteral(variable: solver.newVariable())
        let x1 = SATLiteral(variable: solver.newVariable())
        let x2 = SATLiteral(variable: solver.newVariable())
        let clauses: [[SATLiteral]] = [
            [x0, x1],
            [x0.negated, x2],
            [x1.negated, x2.negated],
            [x0, x2]
        ]
        for c in clauses { solver.addClause(c) }
        var budget = Budget(maxSteps: 100_000)
        let result = try solver.solve(budget: &budget)
        guard case .sat(let model) = result else {
            Issue.record("expected sat, got \(result)")
            return
        }
        for c in clauses {
            let satisfied = c.contains { lit in
                let v = model[lit.variable]
                return lit.isNegated ? !v : v
            }
            #expect(satisfied)
        }
    }

    @Test("CDCL proves pigeonhole PHP(4,3) UNSAT with machine-checked RUP certificate")
    func pigeonholeRUPVerified() throws {
        // 4 pigeons into 3 holes: variables p(i, j) = i * 3 + j for i in 0..<4, j in 0..<3.
        let pigeons = 4
        let holes = 3
        var solver = CDCLSolver(recordProof: true)
        var original: [[SATLiteral]] = []
        for i in 0 ..< pigeons {
            var clause: [SATLiteral] = []
            for j in 0 ..< holes {
                clause.append(SATLiteral(variable: i * holes + j))
            }
            original.append(clause)
            solver.addClause(clause)
        }
        for j in 0 ..< holes {
            for i1 in 0 ..< pigeons {
                for i2 in (i1 + 1) ..< pigeons {
                    let c = [
                        SATLiteral(variable: i1 * holes + j, isNegated: true),
                        SATLiteral(variable: i2 * holes + j, isNegated: true)
                    ]
                    original.append(c)
                    solver.addClause(c)
                }
            }
        }
        var budget = Budget(maxSteps: 200_000)
        let res = try solver.solve(budget: &budget)
        guard case .unsat(let rupProof) = res else {
            Issue.record("expected PHP(4,3) to be UNSAT")
            return
        }
        #expect(RUPChecker.verify(originalClauses: original, proof: rupProof))
    }

    @Test("QF_BV bit-blaster verifies 8-bit arithmetic, signed division, shifts & push/pop")
    func qfbvCoreSemantics() throws {
        let smt = """
            (set-logic QF_BV)
            (declare-const |x| (_ BitVec 8))
            (declare-const |y| (_ BitVec 8))
            (push)
            (assert (and (bvuge |x| (_ bv48 8)) (bvule |x| (_ bv57 8))))
            (check-sat)
            (assert (not (bvule (bvsub |x| (_ bv48 8)) (_ bv9 8))))
            (check-sat)
            (pop)
            (push)
            ; Signed division by 4 of negative number -9 is -2, remainder is -1
            (assert (not (= (bvsdiv (bvneg (_ bv9 8)) (_ bv4 8)) (bvneg (_ bv2 8)))))
            (check-sat)
            (pop)
            (push)
            ; Division by zero obeys SMT-LIB2 total semantics: bvudiv(x, 0) = #xff
            (assert (not (= (bvudiv |x| (_ bv0 8)) #xff)))
            (check-sat)
            (pop)
            (push)
            ; Symbolic shift identity: (x << 1) == x + x
            (assert (not (= (bvshl |x| (_ bv1 8)) (bvadd |x| |x|))))
            (check-sat)
            (pop)
            """
        var budget = Budget(maxSteps: 5_000_000, maxNodes: 500_000)
        let results = try SMTSolver.run(source: smt, budget: &budget)
        #expect(results == [.sat, .unsat, .unsat, .unsat, .unsat])
    }

    @Test("get-model emits exact bit-vector counterexample model on sat and stays clean on unsat")
    func getModelCounterexample() throws {
        let smt = """
            (set-logic QF_BV)
            (declare-const |x| (_ BitVec 8))
            (push)
            (assert (= |x| #x2a))
            (check-sat)
            (get-model)
            (pop)
            (push)
            (assert (and (= |x| #x2a) (not (= |x| #x2a))))
            (check-sat)
            (get-model)
            (pop)
            """
        var budget = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        let (results, output) = try SMTSolver.runWithOutput(source: smt, budget: &budget)
        #expect(results == [.sat, .unsat])
        #expect(output.contains("#x2a"))
    }

    @Test("QF_ABV verifies McCarthy array select/store, congruence, ite & extensionality")
    func qfabvArrays() throws {
        let smt = """
            (set-logic QF_ABV)
            (declare-const |a| (Array (_ BitVec 64) (_ BitVec 64)))
            (declare-const |i| (_ BitVec 64))
            (declare-const |j| (_ BitVec 64))
            (declare-const |v| (_ BitVec 64))
            (push)
            ; Read-over-write at same index: select(store(a, i, v), i) == v
            (assert (not (= (select (store |a| |i| |v|) |i|) |v|)))
            (check-sat)
            (pop)
            (push)
            ; Read-over-write at distinct index: i != j => select(store(a, i, v), j) == select(a, j)
            (assert (and (not (= |i| |j|)) (not (= (select (store |a| |i| |v|) |j|) (select |a| |j|)))))
            (check-sat)
            (pop)
            (push)
            ; Base array congruence: i == j => select(a, i) == select(a, j)
            (assert (and (= |i| |j|) (not (= (select |a| |i|) (select |a| |j|)))))
            (check-sat)
            (pop)
            (push)
            ; Array write without guard CAN change value at another possibly-equal index (sat!)
            (assert (not (= (select (store |a| |i| |v|) |j|) (select |a| |j|))))
            (check-sat)
            (pop)
            (push)
            ; Array ite branch selection
            (assert (and (= |i| (_ bv1 64))
                         (not (= (select (ite (= |i| (_ bv1 64)) (store |a| |i| |v|) |a|) |i|) |v|))))
            (check-sat)
            (pop)
            """
        var budget = Budget(maxSteps: 5_000_000, maxNodes: 500_000)
        let results = try SMTSolver.run(source: smt, budget: &budget)
        #expect(results == [.unsat, .unsat, .unsat, .sat, .unsat])
    }

    @Test("QF_AUFBV verifies uninterpreted function congruence and define-fun expansion")
    func qfaufbvFunctions() throws {
        let smt = """
            (set-logic QF_AUFBV)
            (declare-const |x| (_ BitVec 8))
            (declare-const |y| (_ BitVec 8))
            (declare-fun |f| ((_ BitVec 8)) (_ BitVec 8))
            (define-fun |twice| ((v (_ BitVec 8))) (_ BitVec 8) (bvadd v v))
            (push)
            ; Congruence: x == y => f(f(x)) == f(f(y))
            (assert (and (= |x| |y|) (not (= (|f| (|f| |x|)) (|f| (|f| |y|))))))
            (check-sat)
            (pop)
            (push)
            ; define-fun expansion: twice(x) == x << 1
            (assert (not (= (|twice| |x|) (bvshl |x| (_ bv1 8)))))
            (check-sat)
            (pop)
            (push)
            ; Uninterpreted function can return distinct outputs on distinct inputs (sat)
            (assert (and (not (= |x| |y|)) (not (= (|f| |x|) (|f| |y|)))))
            (check-sat)
            (pop)
            """
        var budget = Budget(maxSteps: 5_000_000, maxNodes: 500_000)
        let results = try SMTSolver.run(source: smt, budget: &budget)
        #expect(results == [.unsat, .unsat, .sat])
    }

    @Test("CongruenceClosure detects transitive congruence conflicts iteratively")
    func congruenceClosureKernel() throws {
        var cc = CongruenceClosure()
        var budget = Budget(maxSteps: 100_000)
        let a = cc.newTerm()
        let b = cc.newTerm()
        let fa = try cc.addApplication(symbol: "f", args: [a], budget: &budget)
        let fb = try cc.addApplication(symbol: "f", args: [b], budget: &budget)
        let ffa = try cc.addApplication(symbol: "f", args: [fa], budget: &budget)
        let ffb = try cc.addApplication(symbol: "f", args: [fb], budget: &budget)
        cc.assertDisequal(ffa, ffb)
        #expect(cc.isConsistent())
        try cc.merge(a, b, budget: &budget)
        #expect(cc.areEqual(fa, fb))
        #expect(cc.areEqual(ffa, ffb))
        #expect(!cc.isConsistent())
    }

    @Test("SMTSolver natively verifies every Proof/smt/*.smt2 file in AemiFormal with zero external Z3")
    func verifyRepoSMTProofs() throws {
        let smtDir = URL(fileURLWithPath: #filePath)
            .deletingLastPathComponent()
            .deletingLastPathComponent()
            .deletingLastPathComponent()
            .appendingPathComponent("Proofs/smt")
        let files = try FileManager.default.contentsOfDirectory(at: smtDir, includingPropertiesForKeys: nil)
            .filter { $0.pathExtension == "smt2" }
            .sorted { $0.lastPathComponent < $1.lastPathComponent }
        #expect(files.count >= 20)

        for file in files {
            let source = try String(contentsOf: file, encoding: .utf8)
            guard let expectLine = source.split(separator: "\n").first(where: { $0.hasPrefix("; expect:") }) else {
                Issue.record("missing `; expect:` header in \(file.lastPathComponent)")
                continue
            }
            let expectedTokens =
                expectLine
                .dropFirst("; expect:".count)
                .split(whereSeparator: \.isWhitespace)
                .compactMap { SMTCheckResult(rawValue: String($0)) }
            var budget = Budget(maxSteps: 20_000_000, maxNodes: 2_000_000)
            let actual = try SMTSolver.run(source: source, budget: &budget)
            #expect(
                actual == expectedTokens,
                "\(file.lastPathComponent): expected \(expectedTokens), got \(actual)"
            )
        }
    }

    @Test("SMTSolver.checkCertified emits independently RUP-verified UNSAT proof certificates")
    func checkCertifiedRUPCertificates() throws {
        // Non-trivial 8-bit modular commutativity + associativity theorem requiring CDCL conflict clauses
        let unsatScript = """
            (set-logic QF_BV)
            (declare-const a (_ BitVec 8))
            (declare-const b (_ BitVec 8))
            (declare-const c (_ BitVec 8))
            (assert (distinct (bvadd (bvadd a b) c) (bvadd a (bvadd c b))))
            (check-sat)
            """
        var budget = Budget(maxSteps: 5_000_000, maxNodes: 500_000)
        let certRes = try SMTSolver.checkCertified(source: unsatScript, budget: &budget)
        #expect(certRes.result == .unsat)
        let cert = try #require(certRes.certificate)
        #expect(cert.verifiedByRUP, "RUPChecker MUST independently verify the CDCL UNSAT proof!")
        #expect(cert.originalClauseCount > 0 && cert.proofStepCount > 0)

        // SAT counterexample returns nil certificate + valid model
        let satScript = """
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (assert (= (bvadd x #x01) #x2a))
            (check-sat)
            """
        var satBudget = Budget(maxSteps: 1_000_000, maxNodes: 100_000)
        let satRes = try SMTSolver.checkCertified(source: satScript, budget: &satBudget)
        #expect(satRes.result == .sat && satRes.certificate == nil)
        #expect(satRes.model["x"]?.smtLiteral == "#x29")
    }

    @Test("QF_ABV extensional constant arrays ((as const (Array K V)) v) support read-over-write and certified UNSAT")
    func extensionalConstantArrays() throws {
        // Zero-initialized 64-bit indexed byte array: reading any unwritten index yields 0, writing idx yields val!
        let validScript = """
            (set-logic QF_ABV)
            (declare-const i (_ BitVec 64))
            (declare-const j (_ BitVec 64))
            (declare-const v (_ BitVec 8))
            (assert (distinct i j))
            (assert
              (let ((z ((as const (Array (_ BitVec 64) (_ BitVec 8))) #x00)))
                (let ((a (store z i v)))
                  (not (and (= (select a i) v) (= (select a j) #x00))))))
            (check-sat)
            """
        var budget = Budget(maxSteps: 5_000_000, maxNodes: 500_000)
        let res = try SMTSolver.checkCertified(source: validScript, budget: &budget)
        #expect(res.result == .unsat)
        #expect(res.certificate?.verifiedByRUP == true)

        // Writing default value back to a constant array equals the constant array (extensionality!)
        let extScript = """
            (set-logic QF_ABV)
            (declare-const k (_ BitVec 16))
            (assert
              (let ((z ((as const (Array (_ BitVec 16) (_ BitVec 8))) #x00)))
                (not (= (store z k #x00) z))))
            (check-sat)
            """
        var extBudget = Budget(maxSteps: 5_000_000, maxNodes: 500_000)
        let extRes = try SMTSolver.checkCertified(source: extScript, budget: &extBudget)
        #expect(extRes.result == .unsat)
        #expect(extRes.certificate?.verifiedByRUP == true)
    }

    @Test("CDCLSolver root-level propagation before reduceDB/vivification never returns spurious SAT")
    func rootLevelPropagationSoundness() throws {
        // Regression test from AemiHTTP HPACKDynamicTable.dynamicRingSlot:
        // Previously triggered a level-0 backjump coinciding with restart/reduceDB/vivification,
        // dropping unpropagated level-0 unit consequences and returning a spurious SAT model.
        let script = """
            (set-logic QF_BV)
            (declare-const |position| (_ BitVec 64))
            (declare-const |count| (_ BitVec 64))
            (assert (and
              (bvsge |count| (_ bv1 64))
              (bvsle |count| (_ bv1000000000 64))
              (bvsge |position| (_ bv0 64))
              (bvslt |position| |count|)
              (not (bvsge (bvsub (bvsub |count| (_ bv1 64)) |position|) (_ bv0 64)))))
            (check-sat)
            """
        var budget = Budget(maxSteps: 10_000_000, maxNodes: 1_000_000)
        let results = try SMTSolver.run(source: script, budget: &budget)
        #expect(results == [.unsat])
    }

    @Test(
        "SSA definitional substitution + (not (=> A P)) narrowing proves chained 64-bit VCs fast & preserves SAT models"
    )
    func ssaDefinitionalSubstitutionAndImplicationNarrowing() throws {
        // 1. UNSAT: 10-step chained 64-bit `bvadd` + `ite` switch merge inside `(not (=> A P))`!
        let unsatScript = """
            (set-logic QF_BV)
            (declare-const p_pos (_ BitVec 64))
            (declare-const p_out_len (_ BitVec 64))
            (declare-const sel1 Bool)
            (declare-const sel2 Bool)
            (declare-const p1 (_ BitVec 64))
            (declare-const p2 (_ BitVec 64))
            (declare-const p3 (_ BitVec 64))
            (declare-const p4 (_ BitVec 64))
            (declare-const p5 (_ BitVec 64))
            (declare-const pm (_ BitVec 64))
            (declare-const pend (_ BitVec 64))
            (assert (= p1 (bvadd p_pos (_ bv8 64))))
            (assert (= p2 (bvadd p1 (_ bv7 64))))
            (assert (= p3 (bvadd p2 (_ bv5 64))))
            (assert (= p4 (bvadd p1 (_ bv9 64))))
            (assert (= p5 (bvadd p4 (_ bv6 64))))
            (assert (= pm (ite sel1 p3 (ite sel2 p5 p2))))
            (assert (= pend (bvadd pm (_ bv2 64))))
            (assert (not (=> (and (bvule p_pos (_ bv999900 64)) (bvule (bvadd p_pos (_ bv40 64)) p_out_len))
                             (and (bvule pend (bvadd p_pos (_ bv40 64))) (bvule pend p_out_len)))))
            (check-sat)
            """
        var budget = Budget(maxSteps: 5_000_000, maxNodes: 500_000)
        let res = try SMTSolver.run(source: unsatScript, budget: &budget)
        #expect(res == [.unsat])

        // 2. SAT: definitional substitution MUST preserve exact `get-model` values for eliminated SSA symbols!
        let satScript = """
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (declare-const y (_ BitVec 8))
            (declare-const z (_ BitVec 8))
            (assert (= y (bvadd x (_ bv5 8))))
            (assert (= z (bvadd y (_ bv3 8))))
            (assert (= z (_ bv18 8)))
            (check-sat)
            (get-model)
            """
        var mBudget = Budget(maxSteps: 500_000, maxNodes: 100_000)
        let parsed = try SMTLibParser.parse(satScript, budget: &mBudget)
        let checked = try SMTSolver.checkModel(script: parsed, budget: &mBudget)
        #expect(checked.result == .sat)
        #expect(checked.model["x"]?.smtLiteral == "#x0a")
        #expect(checked.model["y"]?.smtLiteral == "#x0f")
        #expect(checked.model["z"]?.smtLiteral == "#x12")
    }
}
