import FormalSupport
import TLAPS
import Testing

@Suite("TLAPS Structured Proof Obligations (Roadmap 0024)")
struct TLAPSTests {
    @Test("Inductive invariant proof with <1>1, <1>2, <1>3 QED BY <1>1, <1>2")
    func inductiveInvariantProofDischarged() throws {
        let spec = """
            ---- MODULE BoundedCounterProof ----
            VARIABLES x
            Init == x = 0
            Next == IF x < 10 THEN x' = x + 1 ELSE x' = x
            Inv == x >= 0 /\\ x <= 10

            THEOREM InductiveInv == (Init => Inv) /\\ ((Inv /\\ Next) => (x' >= 0 /\\ x' <= 10))
            PROOF
              <1>1. Init => Inv BY DEF Init, Inv
              <1>2. (Inv /\\ Next) => (x' >= 0 /\\ x' <= 10) BY DEF Inv, Next
              <1>3. QED BY <1>1, <1>2
            ====
            """
        var budget = Budget(maxSteps: 2_000_000)
        let report = try TLAPSChecker.check(source: spec, bitWidth: 8, budget: &budget)
        #expect(report.entries.count == 3)
        #expect(report.allProved)
        #expect(report.failedCount == 0)
        #expect(report.omittedCount == 0)
    }

    @Test("Nested <2> subproof with ASSUME/PROVE and SUFFICES")
    func nestedSubproofAssumeProveAndSuffices() throws {
        let spec = """
            ---- MODULE NestedProof ----
            VARIABLES a, b

            THEOREM SumBound == ASSUME a >= 0, a <= 10, b >= 0, b <= 10 PROVE a + b <= 20
            PROOF
              <1>1. SUFFICES ASSUME a <= 10, b <= 10 PROVE a + b <= 20 OBVIOUS
              <1>2. a + b <= 10 + 10
                <2>1. a <= 10 OBVIOUS
                <2>2. b <= 10 OBVIOUS
                <2>3. QED BY <2>1, <2>2
              <1>3. QED BY <1>2
            ====
            """
        var budget = Budget(maxSteps: 2_000_000)
        let report = try TLAPSChecker.check(source: spec, bitWidth: 8, budget: &budget)
        #expect(report.entries.count == 5)
        #expect(report.allProved)
    }

    @Test("OMITTED step is reported explicitly and never silently accepted")
    func omittedStepReportedExplicitly() throws {
        let spec = """
            ---- MODULE OmittedProof ----
            VARIABLES x

            THEOREM Partial == x = 0 => x >= 0
            PROOF
              <1>1. x = 0 => x >= 0 OMITTED
              <1>2. QED BY <1>1
            ====
            """
        var budget = Budget(maxSteps: 1_000_000)
        let report = try TLAPSChecker.check(source: spec, bitWidth: 8, budget: &budget)
        #expect(report.omittedCount == 1)
        #expect(report.provedCount == 1)
        #expect(!report.allProved)
    }

    @Test("Bogus theorem is rejected with a concrete counterexample")
    func bogusTheoremFailsWithCounterexample() throws {
        let spec = """
            ---- MODULE BogusProof ----
            VARIABLES x

            THEOREM Bogus == x >= 0 => x > 10
            PROOF OBVIOUS
            ====
            """
        var budget = Budget(maxSteps: 1_000_000)
        let report = try TLAPSChecker.check(source: spec, bitWidth: 8, budget: &budget)
        #expect(report.failedCount == 1)
        guard case .failed(let cex) = report.entries[0].status else {
            Issue.record("expected failed obligation")
            return
        }
        let xVal = Int(cex["x"] ?? "")
        #expect(xVal != nil && xVal! >= 0 && xVal! <= 10)
    }
}
