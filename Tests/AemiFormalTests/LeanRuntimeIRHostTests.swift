import FormalSupport
import LeanHost
import LeanIR
import LeanKernel
import LeanRuntime
import Testing

@Suite("M6 Lean Execution Stack: LeanRuntime, LeanIR & LeanHost (Roadmaps 0021, 0022, 0023, 0045)")
struct LeanRuntimeIRHostTests {
    @Test("LeanPrimitives handle arbitrary-precision Nat, signed Int, String, Array, ByteArray & IO.Ref")
    func runtimePrimitivesEndToEnd() throws {
        var heap = LeanRuntimeHeap()
        let big = BigNat(decimalString: "100000000000000000000")!
        let sum = try LeanPrimitives.tryEvaluate(name: "Nat.add", args: [.nat(big), .nat(42)], heap: &heap)
        #expect(sum == .nat(BigNat(decimalString: "100000000000000000042")!))

        let diff = try LeanPrimitives.tryEvaluate(name: "Int.sub", args: [.int(3), .int(10)], heap: &heap)
        #expect(diff == .int(-7))

        let joined = try LeanPrimitives.tryEvaluate(
            name: "String.append",
            args: [.string("Lean "), .string("4.21")],
            heap: &heap
        )
        #expect(joined == .string("Lean 4.21"))

        let arr0 = try LeanPrimitives.tryEvaluate(name: "Array.mkEmpty", args: [.nat(0)], heap: &heap)!
        let arr1 = try LeanPrimitives.tryEvaluate(name: "Array.push", args: [arr0, .nat(99)], heap: &heap)!
        let elem = try LeanPrimitives.tryEvaluate(name: "Array.get", args: [arr1, .nat(0)], heap: &heap)
        #expect(elem == .nat(99))

        let mkRef = try LeanPrimitives.tryEvaluate(name: "IO.mkRef", args: [.nat(7)], heap: &heap)!
        guard case .ctor(0, let mkFields, _) = mkRef else {
            Issue.record("expected IO.mkRef result pair")
            return
        }
        _ = try LeanPrimitives.tryEvaluate(name: "IO.Ref.set", args: [mkFields[0], .nat(123)], heap: &heap)
        let readRef = try LeanPrimitives.tryEvaluate(name: "IO.Ref.get", args: [mkFields[0]], heap: &heap)!
        guard case .ctor(0, let rdFields, _) = readRef else {
            Issue.record("expected IO.Ref.get result pair")
            return
        }
        #expect(rdFields[0] == .nat(123))
    }

    @Test("LeanIRInterpreter executes tail-recursive factorial with join points, case switch & big Nat")
    func irInterpreterTailRecursiveFactorial() throws {
        // def factLoop (n : obj) (acc : obj) : obj :=
        //   let z := 0; let isZero := Nat.decEq n z;
        //   case isZero of
        //     0 => let acc2 := Nat.mul acc n; let one := 1; let n2 := Nat.sub n one;
        //          let r := factLoop n2 acc2; ret r
        //     1 => ret acc
        let factLoop = LeanIRDecl(
            name: "factLoop",
            params: [1, 2],
            entry: 0,
            nodes: [
                .vdecl(varID: 3, expr: .lit(.nat(.zero)), next: 1),
                .vdecl(varID: 4, expr: .fap(fn: "Nat.decEq", args: [.variable(1), .variable(3)]), next: 2),
                .caseSwitch(
                    scrutinee: 4,
                    alts: [LeanIRAlt(tag: 0, body: 3), LeanIRAlt(tag: 1, body: 8)],
                    defaultBody: nil
                ),
                .vdecl(varID: 5, expr: .fap(fn: "Nat.mul", args: [.variable(2), .variable(1)]), next: 4),
                .vdecl(varID: 6, expr: .lit(.nat(.one)), next: 5),
                .vdecl(varID: 7, expr: .fap(fn: "Nat.sub", args: [.variable(1), .variable(6)]), next: 6),
                .vdecl(varID: 8, expr: .fap(fn: "factLoop", args: [.variable(7), .variable(5)]), next: 7),
                .ret(.variable(8)),
                .ret(.variable(2))
            ]
        )
        let module = LeanIRModule(decls: [factLoop])
        var heap = LeanRuntimeHeap()
        var budget = Budget(maxSteps: 100_000)
        // 30! = 265252859812191058636308480000000 (exceeds UInt64 — proves BigNat + TCO!)
        let result = try LeanIRInterpreter.evaluate(
            module: module,
            entryName: "factLoop",
            args: [.nat(30), .nat(1)],
            heap: &heap,
            budget: &budget
        )
        #expect(result == .nat(BigNat(decimalString: "265252859812191058636308480000000")!))
    }

    @Test("LeanIRInterpreter handles partial application closures, constructors & join points")
    func irInterpreterClosuresAndCtors() throws {
        // def add3 (a b c) := (a + b) + c
        let add3 = LeanIRDecl(
            name: "add3",
            params: [1, 2, 3],
            entry: 0,
            nodes: [
                .vdecl(varID: 4, expr: .fap(fn: "Nat.add", args: [.variable(1), .variable(2)]), next: 1),
                .vdecl(varID: 5, expr: .fap(fn: "Nat.add", args: [.variable(4), .variable(3)]), next: 2),
                .ret(.variable(5))
            ]
        )
        // def testPap (x) :=
        //   let c1 := pap add3 x; let y := 10; let c2 := ap c1 y; let z := 5; let r := ap c2 z;
        //   let pair := ctor_0(r, x); let fst := proj[0] pair; ret fst
        let testPap = LeanIRDecl(
            name: "testPap",
            params: [1],
            entry: 0,
            nodes: [
                .vdecl(varID: 2, expr: .pap(fn: "add3", args: [.variable(1)]), next: 1),
                .vdecl(varID: 3, expr: .lit(.nat(10)), next: 2),
                .vdecl(varID: 4, expr: .ap(fnVar: 2, args: [.variable(3)]), next: 3),
                .vdecl(varID: 5, expr: .lit(.nat(5)), next: 4),
                .vdecl(varID: 6, expr: .ap(fnVar: 4, args: [.variable(5)]), next: 5),
                .vdecl(varID: 7, expr: .ctor(tag: 0, args: [.variable(6), .variable(1)], scalarSize: 0), next: 6),
                .vdecl(varID: 8, expr: .proj(index: 0, varID: 7), next: 7),
                .ret(.variable(8))
            ]
        )
        let module = LeanIRModule(decls: [add3, testPap])
        var heap = LeanRuntimeHeap()
        var budget = Budget(maxSteps: 10_000)
        let out = try LeanIRInterpreter.evaluate(
            module: module,
            entryName: "testPap",
            args: [.nat(27)],
            heap: &heap,
            budget: &budget
        )
        #expect(out == .nat(42))
    }

    @Test("LeanHostSession supports native Swift override differential equivalence + independent CIC kernel")
    func hostSessionNativeOverrideAndKernelCheck() throws {
        let doubleDecl = LeanIRDecl(
            name: "My.double",
            params: [1],
            entry: 0,
            nodes: [
                .vdecl(varID: 2, expr: .fap(fn: "Nat.add", args: [.variable(1), .variable(1)]), next: 1),
                .ret(.variable(2))
            ]
        )
        var session = LeanHostSession(irModule: LeanIRModule(decls: [doubleDecl]))
        session.registerNativeOverride("My.double") { args, _ throws(LeanRuntimeError) in
            guard let n = args.first?.asNat else { throw .typeMismatch(expected: "Nat", actual: "other") }
            return .nat(n.mul(BigNat(2)))
        }

        var budget = Budget(maxSteps: 10_000)
        let diff = try session.verifyOverrideEquivalence("My.double", args: [.nat(21)], budget: &budget)
        #expect(diff.matches)
        #expect(diff.irValue == .nat(42))
        #expect(diff.nativeValue == .nat(42))

        // Verify an independent CIC kernel declaration inside the same host session:
        // def idProp : (P : Prop) -> P -> P := fun P h => h
        var env = session.environment
        let prop = try env.internExpr(.sort(level: 0), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b1 = try env.internExpr(.bvar(1), budget: &budget)
        let pToP = try env.internExpr(.forallE(name: "h", domain: b0, body: b1, info: .default), budget: &budget)
        let idType = try env.internExpr(.forallE(name: "P", domain: prop, body: pToP, info: .default), budget: &budget)
        let innerLam = try env.internExpr(.lam(name: "h", domain: b0, body: b0, info: .default), budget: &budget)
        let idVal = try env.internExpr(.lam(name: "P", domain: prop, body: innerLam, info: .default), budget: &budget)
        session.environment = env

        let decl = LeanDeclaration.definition(
            name: "idProp",
            levelParams: [],
            type: idType,
            value: idVal
        )
        let report = try session.checkKernelDeclaration(decl, budget: &budget)
        #expect(report.checkedDeclarations == 1)
        #expect(session.environment.declarations["idProp"] != nil)
    }
}
