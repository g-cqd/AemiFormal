import FormalSupport
import TLACore
import TLC
import Testing

@Suite("Bytecode Evaluator (Roadmap 0009)")
struct BytecodeEvaluatorTests {
    @Test(
        "Bytecode VM matches TLAEvaluator v1 across arithmetic, short-circuit, quantifiers, LET, CASE, sets, records & functions"
    )
    func differentialEquivalenceAcrossAllForms() throws {
        let spec = #"""
            ---- MODULE BytecodeDiff ----
            EXTENDS Integers, Sequences, FiniteSets
            VARIABLES x, y, flag
            Helper(a, b) == (a * 2) + b
            ComplexExpr ==
                LET s == {1, 2, 3, 4} IN
                LET evens == {n \in s : n % 2 = 0} IN
                LET f == [n \in s |-> n + x] IN
                LET r == [a |-> x, b |-> y] IN
                LET c == CASE x = 0 -> 10 [] x = 1 -> 20 [] OTHER -> 30 IN
                /\ (flag => (y >= 0))
                   /\ (\E n \in evens : f[n] = n + x)
                   /\ (\A n \in s : n <= 4)
                   /\ (r.a + r.b = x + y)
                   /\ (Helper(x, y) = x + x + y)
                   /\ (Len(<<x, y, c>>) = 3)
                   /\ (Cardinality(evens) = 2)
                   /\ ([f EXCEPT ![1] = 99][1] = 99)
                   /\ (IF flag THEN c >= 10 ELSE c <= 30)
            ====
            """#
        var budget = Budget(maxSteps: 5_000_000)
        let mod = try TLAParser.parse(spec, budget: &budget)
        guard let def = mod.definitions["ComplexExpr"] else {
            Issue.record("missing ComplexExpr")
            return
        }
        let program = try TLABytecodeCompiler.compile(exprID: def.body, in: mod, budget: &budget)
        var v1 = TLAEvaluator(module: mod, budget: Budget(maxSteps: 5_000_000))
        var vm = TLABytecodeVM(module: mod, budget: Budget(maxSteps: 5_000_000))

        for xv in 0 ... 2 {
            for yv in -1 ... 2 {
                for fv in [false, true] {
                    let st: [String: TLAValue] = ["x": .int(xv), "y": .int(yv), "flag": .bool(fv)]
                    let expected = try v1.eval(def.body, state: st)
                    let actual = try vm.evaluate(program, state: st)
                    #expect(actual == expected)
                }
            }
        }
    }

    @Test("Bytecode VM handles short-circuit division-by-zero protection identically to evaluator v1")
    func shortCircuitProtectsDivisionByZero() throws {
        let spec = #"""
            ---- MODULE ShortCircuit ----
            VARIABLES d
            SafeAnd == (d # 0) /\ (10 \div d > 0)
            SafeOr == (d = 0) \/ (10 \div d > 0)
            SafeImp == (d # 0) => (10 \div d > 0)
            ====
            """#
        var budget = Budget(maxSteps: 1_000_000)
        let mod = try TLAParser.parse(spec, budget: &budget)
        var v1 = TLAEvaluator(module: mod, budget: Budget(maxSteps: 1_000_000))
        var vm = TLABytecodeVM(module: mod, budget: Budget(maxSteps: 1_000_000))

        for name in ["SafeAnd", "SafeOr", "SafeImp"] {
            let body = try #require(mod.definitions[name]?.body)
            let prog = try TLABytecodeCompiler.compile(exprID: body, in: mod, budget: &budget)
            for dv in [0, 2, 5] {
                let st: [String: TLAValue] = ["d": .int(dv)]
                #expect(try vm.evaluate(prog, state: st) == (try v1.eval(body, state: st)))
            }
        }
    }

    @Test("Bytecode VM evaluates primed variables and UNCHANGED identically to evaluator v1")
    func primedAndUnchangedEquivalence() throws {
        let spec = #"""
            ---- MODULE PrimedDiff ----
            VARIABLES a, b
            Step == a' = a + 1 /\ UNCHANGED b
            ====
            """#
        var budget = Budget(maxSteps: 1_000_000)
        let mod = try TLAParser.parse(spec, budget: &budget)
        let body = try #require(mod.definitions["Step"]?.body)
        let prog = try TLABytecodeCompiler.compile(exprID: body, in: mod, budget: &budget)
        var v1 = TLAEvaluator(module: mod, budget: Budget(maxSteps: 1_000_000))
        var vm = TLABytecodeVM(module: mod, budget: Budget(maxSteps: 1_000_000))

        let s0: [String: TLAValue] = ["a": .int(1), "b": .int(7)]
        let sGood: [String: TLAValue] = ["a": .int(2), "b": .int(7)]
        let sBad: [String: TLAValue] = ["a": .int(2), "b": .int(8)]
        #expect(try vm.evaluate(prog, state: s0, nextState: sGood) == (try v1.eval(body, state: s0, nextState: sGood)))
        #expect(try vm.evaluate(prog, state: s0, nextState: sBad) == (try v1.eval(body, state: s0, nextState: sBad)))
        #expect(try vm.evaluate(prog, state: s0, nextState: sGood) == .bool(true))
        #expect(try vm.evaluate(prog, state: s0, nextState: sBad) == .bool(false))
    }

    @Test("Bytecode VM outperforms tree-walk evaluator v1 over 2,000 repeated invariant evaluations")
    func bytecodeThroughputBeatsTreeWalk() throws {
        let spec = #"""
            ---- MODULE BenchInv ----
            VARIABLES a, b, c, d
            Inv == (a >= 0) /\ (a <= 10) /\ (b >= 0) /\ (b <= 10)
                /\ (c >= 0) /\ (d >= 0) /\ (a + b + c + d <= 40)
            ====
            """#
        var budget = Budget(maxSteps: 50_000_000)
        let mod = try TLAParser.parse(spec, budget: &budget)
        let body = try #require(mod.definitions["Inv"]?.body)
        let prog = try TLABytecodeCompiler.compile(exprID: body, in: mod, budget: &budget)

        let states: [[String: TLAValue]] = (0 ..< 20)
            .map { i in
                ["a": .int(i % 11), "b": .int((i * 3) % 11), "c": .int(i % 7), "d": .int(i % 5)]
            }
        let packed = states.map { prog.packState($0) }

        var v1 = TLAEvaluator(module: mod, budget: Budget(maxSteps: 50_000_000))
        let t0 = ContinuousClock.now
        var v1True = 0
        for _ in 0 ..< 100 {
            for st in states where try v1.eval(body, state: st) == .bool(true) {
                v1True += 1
            }
        }
        let v1Elapsed = t0.duration(to: ContinuousClock.now)

        var vm = TLABytecodeVM(module: mod, budget: Budget(maxSteps: 50_000_000))
        let t1 = ContinuousClock.now
        var vmTrue = 0
        for _ in 0 ..< 100 {
            for slots in packed where try vm.evaluate(prog, stateSlots: slots) == .bool(true) {
                vmTrue += 1
            }
        }
        let vmElapsed = t1.duration(to: ContinuousClock.now)
        let v1Ms = Double(v1Elapsed.components.seconds) * 1000.0 + Double(v1Elapsed.components.attoseconds) / 1e15
        let vmMs = Double(vmElapsed.components.seconds) * 1000.0 + Double(vmElapsed.components.attoseconds) / 1e15
        let speedup = vmMs > 0 ? v1Ms / vmMs : 0
        print("BENCH_BYTECODE: v1=\(v1Ms)ms vm=\(vmMs)ms speedup=\(speedup)x")

        #expect(vmTrue == v1True)
        #expect(vmTrue == 2000)
        #expect(vmElapsed < v1Elapsed)
    }

    @Test("Bytecode compiler jumps cleanly past ELSE and remaining CASE arms across all branch combinations")
    func bytecodeIfElseAndCaseJumpTargets() throws {
        let spec = #"""
            ---- MODULE IfCaseJumps ----
            VARIABLES a, b, x, y
            SumIf == (IF a THEN x ELSE 0) + (IF b THEN y ELSE 0)
            PickCase == (CASE a -> 10 [] b -> 20 [] OTHER -> 30) + 1
            ====
            """#
        var budget = Budget(maxSteps: 1_000_000)
        let mod = try TLAParser.parse(spec, budget: &budget)
        let sumBody = try #require(mod.definitions["SumIf"]?.body)
        let caseBody = try #require(mod.definitions["PickCase"]?.body)
        let sumProg = try TLABytecodeCompiler.compile(exprID: sumBody, in: mod, budget: &budget)
        let caseProg = try TLABytecodeCompiler.compile(exprID: caseBody, in: mod, budget: &budget)

        var v1 = TLAEvaluator(module: mod, budget: Budget(maxSteps: 1_000_000))
        var vm = TLABytecodeVM(module: mod, budget: Budget(maxSteps: 1_000_000))

        for a in [false, true] {
            for b in [false, true] {
                let st: [String: TLAValue] = ["a": .bool(a), "b": .bool(b), "x": .int(3), "y": .int(7)]
                #expect(try vm.evaluate(sumProg, state: st) == (try v1.eval(sumBody, state: st)))
                #expect(try vm.evaluate(sumProg, state: st) == .int((a ? 3 : 0) + (b ? 7 : 0)))
                #expect(try vm.evaluate(caseProg, state: st) == (try v1.eval(caseBody, state: st)))
                #expect(try vm.evaluate(caseProg, state: st) == .int((a ? 10 : (b ? 20 : 30)) + 1))
            }
        }
    }
}
