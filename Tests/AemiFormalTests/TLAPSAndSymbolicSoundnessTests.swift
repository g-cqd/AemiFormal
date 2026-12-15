import FormalSupport
import Symbolic
import TLACore
import TLAPS
import Testing

@Suite("TLAPS & Symbolic Soundness Regressions (Audit F05, F15, H6)")
struct TLAPSAndSymbolicSoundnessTests {
    @Test("F05: TLAPS rejects missing QED in subproof, missing top-level QED, and unclosed SUFFICES subproof")
    func f05TLAPSScopeClosingAndSuffices() throws {
        let missingSubQED = """
            ---- MODULE M ----
            VARIABLES x
            THEOREM T == x = x + 1
            PROOF
              <1>1. x = x + 1
                <2>1. x = x OBVIOUS
              <1>2. QED BY <1>1
            ====
            """
        let noTopQED = """
            ---- MODULE M ----
            VARIABLES x
            THEOREM T == x = x + 1
            PROOF
              <1>1. x = x OBVIOUS
            ====
            """
        let sufficesSubproof = """
            ---- MODULE M ----
            VARIABLES x
            THEOREM T == x = x + 1
            PROOF
              <1>1. SUFFICES x = x
                <2>1. x = 0 \\/ x /= 0 OBVIOUS
              <1>2. QED OBVIOUS
            ====
            """
        let sufficesSubproofWithQEDFalse = """
            ---- MODULE M ----
            VARIABLES x
            THEOREM T == x = x + 1
            PROOF
              <1>1. SUFFICES x = x
                <2>1. QED OBVIOUS
              <1>2. QED OBVIOUS
            ====
            """
        for (label, spec) in [
            ("missing-qed-in-subproof", missingSubQED),
            ("no-top-qed", noTopQED),
            ("suffices-subproof", sufficesSubproof),
            ("suffices-subproof-with-qed-false", sufficesSubproofWithQEDFalse)
        ] {
            var b = Budget(maxSteps: 1_000_000)
            let rep = try? TLAPSChecker.check(source: spec, bitWidth: 16, budget: &b)
            #expect(rep?.allProved != true, "\(label) must NEVER be reported allProved!")
        }

        // Valid SUFFICES with a real proving subproof MUST still pass!
        let validSufficesSub = """
            ---- MODULE M ----
            VARIABLES x
            THEOREM T == (x >= 0 /\\ x <= 100) => x + 1 >= 1
            PROOF
              <1>1. SUFFICES ASSUME x >= 0, x <= 100 PROVE x + 1 >= 1
                <2>1. QED OBVIOUS
              <1>2. QED OBVIOUS
            ====
            """
        var bv = Budget(maxSteps: 1_000_000)
        let validRep = try TLAPSChecker.check(source: validSufficesSub, bitWidth: 16, budget: &bv)
        #expect(validRep.allProved)
    }

    @Test("F15: TLAPS and Symbolic reject wraparound/domain-bound theorems and implement floor div/mod")
    func f15IntegerOverflowAndFloorDivMod() throws {
        // 1. TLAPS wraparound and bounded-range false theorems (TLAPS-3): must fail or throw (NEVER allProved)
        let wrap16 = """
            ---- MODULE M ----
            VARIABLES x
            THEOREM T == x * 65536 = 0
            PROOF OBVIOUS
            ====
            """
        let boundedRange = """
            ---- MODULE M ----
            VARIABLES x
            THEOREM T == x <= 32767
            PROOF OBVIOUS
            ====
            """
        let addOverflow = """
            ---- MODULE M ----
            VARIABLES x
            THEOREM T == (x > 0) => (x + 1 > 0)
            PROOF OBVIOUS
            ====
            """
        for (label, spec) in [
            ("wraparound-16", wrap16),
            ("bounded-range", boundedRange),
            ("add-overflow", addOverflow)
        ] {
            var b = Budget(maxSteps: 2_000_000)
            let rep = try? TLAPSChecker.check(source: spec, bitWidth: 16, budget: &b)
            #expect(rep?.allProved != true, "\(label) must NOT be proved over mathematical integers")
        }

        // 2. TLAPS floor div/mod: -7 \div 2 = -4 and -7 % 2 = 1 (NOT -3 / -1!)
        let tlapsDivWrong = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            THEOREM T == (x = 0 - 7) => ((x \\div 2 = 0 - 3) /\\ (x % 2 = 0 - 1))
            PROOF OBVIOUS
            ====
            """
        let tlapsDivRight = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            THEOREM T == (x = 0 - 7) => ((x \\div 2 = 0 - 4) /\\ (x % 2 = 1))
            PROOF OBVIOUS
            ====
            """
        var bWrong = Budget(maxSteps: 2_000_000)
        #expect(!(try TLAPSChecker.check(source: tlapsDivWrong, bitWidth: 16, budget: &bWrong).allProved))
        var bRight = Budget(maxSteps: 2_000_000)
        #expect(try TLAPSChecker.check(source: tlapsDivRight, bitWidth: 16, budget: &bRight).allProved)

        // 3. Symbolic: overflow.tla (x' = x + 1, Inv == x <= 32767) MUST NOT be PROVED by inductive or IC3!
        let overflowSpec = """
            ---- MODULE M ----
            VARIABLES x
            Init == x = 0
            Next == x' = x + 1
            Inv == x <= 32767
            ====
            """
        var bMod = Budget(maxSteps: 500_000)
        let overflowMod = try TLAParser.parse(overflowSpec, budget: &bMod)
        var bInd = Budget(maxSteps: 2_000_000)
        let indRes = try SymbolicChecker.checkInductive(
            module: overflowMod,
            config: SymbolicConfig(bitWidth: 16),
            budget: &bInd
        )
        if case .proved = indRes { Issue.record("overflow.tla must NOT be proved by inductive") }
        var bIC3 = Budget(maxSteps: 2_000_000)
        let ic3Res = try SymbolicChecker.checkIC3(
            module: overflowMod,
            config: SymbolicConfig(bitWidth: 16, maxDepth: 4),
            budget: &bIC3
        )
        if case .proved = ic3Res { Issue.record("overflow.tla must NOT be proved by IC3") }

        // 4. Symbolic: floor div/mod matches TLA+ Integers
        let divWrongSpec = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0 - 7
            Next == x' = x
            Inv == (x \\div 2 = 0 - 3) /\\ (x % 2 = 0 - 1)
            ====
            """
        let divRightSpec = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0 - 7
            Next == x' = x
            Inv == (x \\div 2 = 0 - 4) /\\ (x % 2 = 1)
            ====
            """
        var bp = Budget(maxSteps: 500_000)
        let mWrong = try TLAParser.parse(divWrongSpec, budget: &bp)
        let mRight = try TLAParser.parse(divRightSpec, budget: &bp)
        var b1 = Budget(maxSteps: 2_000_000)
        let rWrong = try SymbolicChecker.checkInductive(
            module: mWrong,
            config: SymbolicConfig(bitWidth: 16),
            budget: &b1
        )
        if case .counterexample = rWrong {
        } else {
            Issue.record("expected counterexample for divmod-wrong, got \(rWrong)")
        }
        var b2 = Budget(maxSteps: 2_000_000)
        let rRight = try SymbolicChecker.checkInductive(
            module: mRight,
            config: SymbolicConfig(bitWidth: 16),
            budget: &b2
        )
        if case .proved = rRight {} else { Issue.record("expected proved for divmod, got \(rRight)") }
    }

    @Test("RT-SYM1, RT-SYM2, RT-TLAPS1: rejects .or overflow suppression and unbounded Z integer theorems")
    func redTeamSymbolicAndTLAPSRegressions() throws {
        // RT-SYM1: ~((x + 1 > 0) \/ FALSE) at x = 32767 must NOT be proved in any mode
        let orSuppress = """
            ---- MODULE M ----
            VARIABLES x
            Init == x = 32767
            Next == x' = x
            Inv == ~((x + 1 > 0) \\/ FALSE)
            ====
            """
        // RT-SYM2: Init == x >= 0, Inv == (x \div 16) <= 8192 is FALSE over Z (x = 160000)
        let falseInit = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            Init == x >= 0
            Next == x' = x
            Inv == (x \\div 16) <= 8192
            ====
            """
        for (label, spec) in [("or-suppress", orSuppress), ("false-init", falseInit)] {
            var bp = Budget(maxSteps: 500_000)
            let mod = try TLAParser.parse(spec, budget: &bp)
            var b1 = Budget(maxSteps: 2_000_000)
            if case .proved = try SymbolicChecker.checkInductive(
                module: mod,
                config: SymbolicConfig(bitWidth: 16),
                budget: &b1
            ) {
                Issue.record("\(label) must NOT be proved by inductive")
            }
            var b2 = Budget(maxSteps: 2_000_000)
            if case .proved = try SymbolicChecker.checkKInduction(
                module: mod,
                config: SymbolicConfig(bitWidth: 16, maxDepth: 2),
                budget: &b2
            ) {
                Issue.record("\(label) must NOT be proved by k-induction")
            }
            var b3 = Budget(maxSteps: 2_000_000)
            if case .proved = try SymbolicChecker.checkIC3(
                module: mod,
                config: SymbolicConfig(bitWidth: 16, maxDepth: 2),
                budget: &b3
            ) {
                Issue.record("\(label) must NOT be proved by IC3")
            }
        }

        // RT-TLAPS1: false theorem over Z whose counterexample exceeds 18 bits
        let tlapsFalseDiv = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            THEOREM FalseOverZ == (x \\div 16) <= 8192
            PROOF OBVIOUS
            ====
            """
        var bt = Budget(maxSteps: 2_000_000)
        let rep = try TLAPSChecker.check(source: tlapsFalseDiv, bitWidth: 16, budget: &bt)
        #expect(!rep.allProved)
    }

    @Test("RT2-TLAPS1 & RT2-SYM1: finite-range premise/Init vacuity cannot prove FALSE over Z")
    func redTeamRound2VacuousPremiseRegressions() throws {
        let tlapsVac = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            THEOREM Boom == ((x \\div 16) > 32767) => FALSE
            PROOF OBVIOUS
            ====
            """
        var bt = Budget(maxSteps: 2_000_000)
        let rep = try TLAPSChecker.check(source: tlapsVac, bitWidth: 16, budget: &bt)
        #expect(!rep.allProved)

        let symVac = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLES x
            Init == (x \\div 16) > 32767
            Next == x' = x
            Inv == FALSE
            ====
            """
        var bp = Budget(maxSteps: 500_000)
        let mod = try TLAParser.parse(symVac, budget: &bp)
        var b1 = Budget(maxSteps: 2_000_000)
        if case .proved = try SymbolicChecker.checkInductive(
            module: mod,
            config: SymbolicConfig(bitWidth: 16),
            budget: &b1
        ) {
            Issue.record("vacuous Init at 16-bit must NOT be proved by inductive")
        }
        var b2 = Budget(maxSteps: 2_000_000)
        if case .proved = try SymbolicChecker.checkKInduction(
            module: mod,
            config: SymbolicConfig(bitWidth: 16, maxDepth: 2),
            budget: &b2
        ) {
            Issue.record("vacuous Init at 16-bit must NOT be proved by k-induction")
        }
        var b3 = Budget(maxSteps: 2_000_000)
        if case .proved = try SymbolicChecker.checkIC3(
            module: mod,
            config: SymbolicConfig(bitWidth: 16, maxDepth: 2),
            budget: &b3
        ) {
            Issue.record("vacuous Init at 16-bit must NOT be proved by IC3")
        }
    }
}
