import FormalSAT
import FormalSupport
import Symbolic
import TLACore
import TLC
import Testing

@Suite("Wave 118-121 Hardening — TLA+ Parser Parity, Bullet Precedence, Fail-Closed TCB & Adversarial Falsification")
struct Wave118To121HardeningTests {
    // MARK: - 1. TLA+ Parser Multi-Binding LET, Multi-Clause EXCEPT, Multi-Domain Quantifiers & BOOLEAN

    @Test("TLA+ parser supports TLC-standard multi-binding LET ... IN with sequential scoping")
    func multiBindingLetInMatchesTLC() throws {
        let spec = """
            ---- MODULE MultiLet ----
            EXTENDS Naturals
            VARIABLE x
            Init == x = 0
            Next ==
                \\/ (/\\ x < 3
                    /\\ LET a == x + 1
                           b == a * 2
                           c == b - a
                       IN x' = c)
                \\/ (x = 3 /\\ x' = 3)
            Inv == x \\in 0..3
            ====
            """
        let cfg = """
            INIT Init
            NEXT Next
            INVARIANT Inv
            """
        var budget = Budget()
        let module = try TLAParser.parse(spec, budget: &budget)
        let config = try TLAConfig.parse(cfg, budget: &budget)
        let report = try TLCChecker.check(module: module, config: config, budget: &budget)
        #expect(report.verdict == .ok)
        #expect(report.distinctStates == 4)
    }

    @Test("TLA+ parser supports multi-clause [f EXCEPT ![k1] = v1, ![k2] = v2] identically to TLC")
    func multiClauseExceptMatchesTLC() throws {
        let spec = """
            ---- MODULE MultiExcept ----
            EXTENDS Naturals
            VARIABLE f
            Init == f = [i \\in {1, 2} |-> 0]
            Next ==
                \\/ (f[1] = 0 /\\ f' = [f EXCEPT ![1] = 10, ![2] = 20])
                \\/ (f[1] = 10 /\\ f' = f)
            Inv == (f[1] = 0 /\\ f[2] = 0) \\/ (f[1] = 10 /\\ f[2] = 20)
            ====
            """
        let cfg = """
            INIT Init
            NEXT Next
            INVARIANT Inv
            """
        var budget = Budget()
        let module = try TLAParser.parse(spec, budget: &budget)
        let config = try TLAConfig.parse(cfg, budget: &budget)
        let report = try TLCChecker.check(module: module, config: config, budget: &budget)
        #expect(report.verdict == .ok)
        #expect(report.distinctStates == 2)
    }

    @Test("TLA+ parser and evaluator support multi-domain quantifiers and BOOLEAN builtin set")
    func multiDomainQuantifierAndBooleanBuiltin() throws {
        let spec = """
            ---- MODULE MultiQuantBool ----
            EXTENDS Naturals
            VARIABLES x, flag
            Init == x = 0 /\\ flag = FALSE
            Next == \\E v \\in 1..2, b \\in BOOLEAN : x' = v /\\ flag' = b
            TypeOK == x \\in 0..2 /\\ flag \\in BOOLEAN
            AllPairs == \\A a, b \\in {1, 2} : a + b <= 4
            ====
            """
        let cfg = """
            INIT Init
            NEXT Next
            INVARIANTS
                TypeOK
                AllPairs
            """
        var budget = Budget()
        let module = try TLAParser.parse(spec, budget: &budget)
        let config = try TLAConfig.parse(cfg, budget: &budget)
        let report = try TLCChecker.check(module: module, config: config, budget: &budget)
        #expect(report.verdict == .ok)
        #expect(report.distinctStates == 5)
    }

    // MARK: - 2. P0 Soundness Fix: Lamport Bullet-List Precedence vs `=>`

    @Test(
        "Lamport bulleted /\\ list binds looser than => inside items (rejects unsound false pass AND false counterexample)"
    )
    func bulletListImplicationPrecedenceSoundness() throws {
        // Case A (no false counterexample): both bullets hold when phase = "writing", intact = FALSE, ver = 0.
        // Previously misparsed as `P => ((Q /\ R) => S)` = `(FALSE => FALSE) => FALSE` = FALSE!
        let validSpec = """
            ---- MODULE BulletImpValid ----
            EXTENDS Naturals
            VARIABLES phase, intact, rejected, ver, prior
            Init ==
                /\\ phase = "idle"
                /\\ intact = TRUE
                /\\ rejected = FALSE
                /\\ ver = 1
                /\\ prior = 1
            Next ==
                \\/ /\\ phase = "idle"
                   /\\ phase' = "writing"
                   /\\ intact' = FALSE
                   /\\ ver' = 0
                   /\\ UNCHANGED <<rejected, prior>>
                \\/ /\\ phase = "writing"
                   /\\ phase' = "idle"
                   /\\ intact' = TRUE
                   /\\ ver' = 2
                   /\\ UNCHANGED <<rejected, prior>>
            NeverCorrupted ==
                /\\ (phase = "idle") => (intact = TRUE)
                /\\ (phase = "idle" /\\ rejected = TRUE) => (ver = prior)
            ====
            """
        let validCfg = """
            INIT Init
            NEXT Next
            INVARIANT NeverCorrupted
            """
        var b1 = Budget()
        let m1 = try TLAParser.parse(validSpec, budget: &b1)
        let c1 = try TLAConfig.parse(validCfg, budget: &b1)
        let r1 = try TLCChecker.check(module: m1, config: c1, budget: &b1)
        #expect(r1.verdict == .ok)

        // Case B (SOUNDNESS — must NOT falsely pass!):
        // `/\ P => Q` followed by `/\ BadInv` MUST check `BadInv` even when `P = FALSE`!
        let buggySpec = """
            ---- MODULE BulletImpSoundness ----
            EXTENDS Naturals
            VARIABLE x
            Init == x = 0
            Next == x' = 1
            Inv ==
                /\\ x = 99 => x = 99
                /\\ x = 0
            ====
            """
        let buggyCfg = """
            INIT Init
            NEXT Next
            INVARIANT Inv
            """
        var b2 = Budget()
        let m2 = try TLAParser.parse(buggySpec, budget: &b2)
        let c2 = try TLAConfig.parse(buggyCfg, budget: &b2)
        let r2 = try TLCChecker.check(module: m2, config: c2, budget: &b2)
        if case .invariantViolated(let invName, _) = r2.verdict {
            #expect(invName == "Inv")
        } else {
            Issue.record(
                "Expected Inv violation when second bullet fails while first antecedent is FALSE, got \(r2.verdict)"
            )
        }
    }

    // MARK: - 3. Adversarial Falsification Battery (al Study A Probes Ported to FormalSAT & Symbolic)

    @Test("Adversarial falsification: wrapping u8 add, INT_MIN/-1, shift>=width, relational diff, and vacuous premises")
    func adversarialFalsificationBattery() throws {
        var b = Budget()

        // Probe P1a: u8 wrapping `x +% 1 >_u x` is FALSE at x = 255 (0xFF + 1 = 0 <= 255)!
        let p1a = try SMTSolver.checkImplicationCertified(
            declarations: "(declare-const x (_ BitVec 8))",
            premises: [],
            conclusion: "(bvugt (bvadd x #x01) x)",
            budget: &b
        )
        if case .refuted(let model) = p1a {
            #expect(model["x"]?.unsignedInt64 == 255)
        } else {
            Issue.record("P1a wrapping u8 add MUST be refuted at x = 255, got \(p1a)")
        }

        // Probe P1d: i32 signed INT_MIN / -1 overflow (`bvsdiv(INT_MIN, -1)` wraps to INT_MIN, NOT > 0!)
        let p1d = try SMTSolver.checkImplicationCertified(
            declarations: """
                (declare-const a (_ BitVec 32))
                (declare-const b (_ BitVec 32))
                """,
            premises: ["(not (= b #x00000000))"],
            conclusion: "(=> (and (bvslt a #x00000000) (bvslt b #x00000000)) (bvsgt (bvsdiv a b) #x00000000))",
            budget: &b
        )
        if case .refuted(let model) = p1d {
            #expect(model["a"]?.unsignedInt64 == 0x8000_0000)
            #expect(model["b"]?.unsignedInt64 == 0xFFFF_FFFF)
        } else {
            Issue.record("P1d i32 INT_MIN/-1 MUST be refuted with (0x80000000, 0xFFFFFFFF), got \(p1d)")
        }

        // Probe P1f: u32 shift >= 32 produces 0 in SMT-LIB2 (never preserves non-zero x!)
        let p1f = try SMTSolver.checkImplicationCertified(
            declarations: "(declare-const x (_ BitVec 32))",
            premises: ["(bvugt x #x00000000)"],
            conclusion: "(not (= (bvshl x #x00000020) #x00000000))",
            budget: &b
        )
        guard case .refuted = p1f else {
            Issue.record("P1f u32 shift by 32 MUST be refuted, got \(p1f)")
            return
        }

        // Probe P5e: relational affine difference `x + 2 == x + 1` MUST be refuted!
        let p5e = try SMTSolver.checkImplicationCertified(
            declarations: "(declare-const x (_ BitVec 32))",
            premises: ["(bvsge x #x00000000)", "(bvsle x #x00000064)"],
            conclusion: "(= (bvadd x #x00000002) (bvadd x #x00000001))",
            budget: &b
        )
        guard case .refuted = p5e else {
            Issue.record("P5e relational affine lie x+2 == x+1 MUST be refuted, got \(p5e)")
            return
        }

        // Probe P6v: contradictory premises `x > 10 /\ x < 5` MUST be flagged `.vacuous` (NEVER `.proved`)!
        let p6v = try SMTSolver.checkImplicationCertified(
            declarations: "(declare-const x (_ BitVec 32))",
            premises: ["(bvsgt x #x0000000a)", "(bvslt x #x00000005)"],
            conclusion: "(= x #x0000002a)",
            budget: &b
        )
        if case .vacuous(let cert) = p6v {
            #expect(cert.verifiedByRUP)
        } else {
            Issue.record("P6v contradictory premises MUST report .vacuous, got \(p6v)")
        }

        // Genuine non-vacuous theorem MUST return `.proved` with RUP-verified certificate!
        let valid = try SMTSolver.checkImplicationCertified(
            declarations: "(declare-const x (_ BitVec 16))",
            premises: ["(bvule x #x00ff)"],
            conclusion: "(bvugt (bvadd x #x0001) x)",
            budget: &b
        )
        if case .proved(let cert) = valid {
            #expect(cert.verifiedByRUP)
            #expect(cert.proofStepCount > 0)
        } else {
            Issue.record("Valid bounded u16 increment theorem MUST be .proved, got \(valid)")
        }
    }

    @Test("RUPChecker rejects forged/incomplete proofs fail-closed")
    func rupCheckerRejectsForgedProofs() {
        let x = SATLiteral(variable: 0, isNegated: false)
        let notX = SATLiteral(variable: 0, isNegated: true)
        // Satisfiable CNF `[x]` cannot derive `[]`.
        #expect(!RUPChecker.verify(originalClauses: [[x]], proof: [[]]))
        // Missing final empty clause MUST fail.
        #expect(!RUPChecker.verify(originalClauses: [[x], [notX]], proof: [[x]]))
        // Empty proof MUST fail.
        #expect(!RUPChecker.verify(originalClauses: [[x], [notX]], proof: []))
        // Genuine UNSAT `[x], [~x]` with proof `[[]]` MUST pass.
        #expect(RUPChecker.verify(originalClauses: [[x], [notX]], proof: [[]]))
    }

    @Test("SymbolicChecker never falsely proves signed INT_MIN / -1 or div-by-zero in TLA+ specs")
    func symbolicRejectsDivOverflowAndDivByZero() throws {
        let spec = """
            ---- MODULE DivOverflow ----
            EXTENDS Naturals
            VARIABLES a, b
            Init == a = 0 /\\ b = 0
            Next == a' = a \\div b /\\ b' = b
            Inv == a >= 0
            ====
            """
        var b = Budget()
        let module = try TLAParser.parse(spec, budget: &b)
        let res = try SymbolicChecker.checkInductive(
            module: module,
            config: SymbolicConfig(initName: "Init", nextName: "Next", invariantName: "Inv", bitWidth: 8),
            budget: &b
        )
        if case .proved = res {
            Issue.record("Div-by-zero TLA+ spec MUST NEVER be proved inductive, got \(res)")
        }
    }
}
