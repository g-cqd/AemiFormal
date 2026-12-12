import FormalOracle
import Testing

@Suite("Oracle Runner & Conformance Harness (Roadmap 0043)")
struct FormalOracleTests {
    @Test("Java TLC output parser extracts ok verdict, distinct/generated counts, diameter, and violations")
    func javaTLCOutputParsing() {
        let okLog = """
            TLC2 Version 2.19 of 08 August 2024
            Running breadth-first search Model-Checking with fp 42 and seed 1
            Model checking completed. No error has been found.
            145 states generated, 64 distinct states found, 0 states left on queue.
            The depth of the complete state graph search is 9.
            """
        let okRes = OracleOutputParser.parseJavaTLC(stdout: okLog, stderr: "", exitCode: 0)
        #expect(okRes.verdict == .ok)
        #expect(okRes.distinctStates == 64)
        #expect(okRes.transitionsChecked == 145)
        #expect(okRes.diameter == 9)

        let bugLog = """
            Error: Invariant NotSolved is violated.
            34 states generated, 16 distinct states found, 0 states left on queue.
            """
        let bugRes = OracleOutputParser.parseJavaTLC(stdout: bugLog, stderr: "", exitCode: 12)
        #expect(bugRes.verdict == .invariantViolated(name: "NotSolved"))
        #expect(bugRes.verdict.isViolation)
        #expect(bugRes.distinctStates == 16)
    }

    @Test("SANY XML parser extracts module name, operators, located nodes, and max level")
    func sanyXMLParsing() {
        let sampleXML = """
            <modules><ModuleNode><uniquename>LineSplitter</uniquename>
            <OpDefNode><location/><level>0</level></OpDefNode>
            <UserDefinedOpKind><location/><level>2</level></UserDefinedOpKind>
            <OpDefNode><location/><level>3</level></OpDefNode>
            </ModuleNode></modules>
            """
        let report = OracleOutputParser.parseSANXXML(sampleXML)
        #expect(report.moduleName == "LineSplitter")
        #expect(report.operatorCount == 3)
        #expect(report.locatedNodeCount == 3)
        #expect(report.maxLevel == 3)
    }

    @Test("Corpus runner verifies expected distinct-state count and recognizes .buggy.cfg as must-fail")
    func corpusRunnerAndBuggyControl() {
        let dieHardSpec = #"""
            ---- MODULE DieHardOracle ----
            VARIABLES small, big
            Init == small = 0 /\ big = 0
            FillSmall == small' = 3 /\ big' = big
            FillBig == big' = 5 /\ small' = small
            EmptySmall == small' = 0 /\ big' = big
            EmptyBig == big' = 0 /\ small' = small
            SmallToBig ==
                IF small + big <= 5
                THEN big' = small + big /\ small' = 0
                ELSE big' = 5 /\ small' = small - (5 - big)
            BigToSmall ==
                IF small + big <= 3
                THEN small' = small + big /\ big' = 0
                ELSE small' = 3 /\ big' = big - (3 - small)
            Next == FillSmall \/ FillBig \/ EmptySmall \/ EmptyBig \/ SmallToBig \/ BigToSmall
            TypeOK == small >= 0 /\ small <= 3 /\ big >= 0 /\ big <= 5
            NotSolved == big # 4
            ====
            """#
        let safeCase = OracleCorpusCase(
            name: "DieHard.safe",
            specText: dieHardSpec,
            cfgText: "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            configName: "DieHard.cfg",
            expectedDistinctStates: 16
        )
        #expect(!safeCase.isBuggyControl)
        let safeCmp = OracleRunner.verifyCorpusCase(safeCase)
        #expect(safeCmp.passed)
        #expect(safeCmp.candidateDistinctStates == 16)

        let buggyCase = OracleCorpusCase(
            name: "DieHard.buggy",
            specText: dieHardSpec,
            cfgText: "INIT Init\nNEXT Next\nINVARIANT NotSolved\n",
            configName: "DieHard.buggy.cfg"
        )
        #expect(buggyCase.isBuggyControl)
        let buggyCmp = OracleRunner.verifyCorpusCase(buggyCase)
        #expect(buggyCmp.passed)
        #expect(buggyCmp.candidateVerdict == .invariantViolated(name: "NotSolved"))

        let falsePassBuggy = OracleCorpusCase(
            name: "DieHard.brokenControl",
            specText: dieHardSpec,
            cfgText: "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            configName: "DieHard.buggy.cfg"
        )
        let falsePassCmp = OracleRunner.verifyCorpusCase(falsePassBuggy)
        #expect(!falsePassCmp.passed)
    }

    @Test("Differential SMT oracle compares FormalSAT against Z3 on QF_BV sat & unsat benchmarks")
    func differentialSMTWithZ3() {
        let unsatScript = """
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (assert (not (= (bvadd x (_ bv0 8)) x)))
            (check-sat)
            """
        let unsatCmp = OracleRunner.compareSMTWithZ3(smt2Source: unsatScript)
        #expect(unsatCmp.passed)
        #expect(unsatCmp.candidateVerdict == .unsat)

        let satScript = """
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (assert (= (bvadd x (_ bv5 8)) (_ bv12 8)))
            (check-sat)
            """
        let satCmp = OracleRunner.compareSMTWithZ3(smt2Source: satScript)
        #expect(satCmp.passed)
        #expect(satCmp.candidateVerdict == .sat)
    }
}
