import FormalSupport
import LeanKernel
import Testing

struct LeanKernelTests {
    /// Minimal `lean4export` fixture declaring polymorphic `id` and `propId` theorem.
    private static let validExport = """
        0.1.0
        1 #NS 0 u
        2 #NS 0 A
        3 #NS 0 x
        4 #NS 0 id
        5 #NS 0 propId
        1 #UP 1
        2 #US 0
        0 #ES 1
        1 #EV 0
        2 #EV 1
        3 #EP #BD 3 1 2
        4 #EP #BD 2 0 3
        5 #EL #BD 3 1 1
        6 #EL #BD 2 0 5
        #DEF 4 4 6 1
        7 #ES 0
        8 #EP #BD 3 1 2
        9 #EP #BD 2 7 8
        10 #EC 4 0
        #THM 5 9 10
        """

    @Test func `LeanExportParser and LeanChecker verify polymorphic definitions and theorems`() throws {
        var budget = Budget()
        let env = try LeanExportParser.parse(Self.validExport, budget: &budget)
        #expect(env.declarationOrder == ["id", "propId"])

        var checker = LeanChecker(env: env, budget: budget)
        let report = try checker.checkAll()
        #expect(report.checkedDeclarations == 2)
        #expect(report.axiomsByDeclaration["id"] == [])
        #expect(report.axiomsByDeclaration["propId"] == [])

        var emitBudget = Budget()
        let bundle = try LeanStandardEmitter.emitProject(
            moduleName: "CheckedExport",
            environment: env,
            budget: &emitBudget
        )
        #expect(bundle.files["lean-toolchain"] == "leanprover/lean4:v4.21.0\n")
        #expect(bundle.files["lakefile.toml"]?.contains("name = \"CheckedExport\"") == true)
        let leanSrc = try #require(bundle.files["CheckedExport.lean"])
        #expect(leanSrc.contains("def id.{u}"))
        #expect(leanSrc.contains("theorem propId"))
    }

    @Test func `LeanChecker rejects ill-typed proof terms`() throws {
        // Declares `bad : (A : Prop) -> (x : A) -> A` with value `fun (A : Prop) => A` (wrong type!).
        let corrupted = """
            0.1.0
            1 #NS 0 A
            2 #NS 0 x
            3 #NS 0 bad
            0 #ES 0
            1 #EV 0
            2 #EV 1
            3 #EP #BD 2 1 2
            4 #EP #BD 1 0 3
            5 #EL #BD 1 0 1
            #THM 3 4 5
            """
        var budget = Budget()
        let env = try LeanExportParser.parse(corrupted, budget: &budget)
        var checker = LeanChecker(env: env, budget: budget)
        #expect(
            throws: LeanError.typeMismatch(
                declaration: "bad",
                detail: "inferred value type does not match declared type"
            )
        ) {
            _ = try checker.checkAll()
        }
    }

    @Test func `LeanChecker rejects sorryAx and unallowlisted axioms transitively`() throws {
        // Declares `sorryAx : (A : Prop) -> A` and `cheat : (A : Prop) -> A := fun A => sorryAx A`.
        let withSorry = """
            0.1.0
            1 #NS 0 A
            2 #NS 0 sorryAx
            3 #NS 0 cheat
            0 #ES 0
            1 #EV 0
            2 #EP #BD 1 0 1
            #AX 2 2
            3 #EC 2
            4 #EA 3 1
            5 #EL #BD 1 0 4
            #THM 3 2 5
            """
        var budget = Budget()
        let env = try LeanExportParser.parse(withSorry, budget: &budget)
        var checker = LeanChecker(env: env, budget: budget)
        #expect(throws: LeanError.disallowedAxiom(declaration: "cheat", axiom: "sorryAx")) {
            _ = try checker.checkAll()
        }
    }

    @Test func `LeanChecker checks beta reduction, eta conversion, and universe imax equivalence`() throws {
        var budget = Budget()
        var env = LeanEnvironment()
        let u0 = 0
        let u1 = try env.internLevel(.succ(u0), budget: &budget)
        let imaxZero = try env.internLevel(.imax(u1, u0), budget: &budget)
        #expect(try env.isLevelEquiv(u0, imaxZero, budget: &budget))

        let prop = try env.internExpr(.sort(level: u0), budget: &budget)
        let type0 = try env.internExpr(.sort(level: u1), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        // `A : Type 0`, `f : A -> A`
        try env.add(.axiom(name: "A", levelParams: [], type: type0))
        let constA = try env.internExpr(.const(name: "A", levels: []), budget: &budget)
        let arrowAA = try env.internExpr(
            .forallE(name: "x", domain: constA, body: constA, info: .default),
            budget: &budget
        )
        try env.add(.axiom(name: "f", levelParams: [], type: arrowAA))
        let constF = try env.internExpr(.const(name: "f", levels: []), budget: &budget)

        // `(fun (x : A) => f x)` is definitionally equal to `f` by η-conversion.
        let appFx = try env.internExpr(.app(fn: constF, arg: b0), budget: &budget)
        let etaF = try env.internExpr(.lam(name: "x", domain: constA, body: appFx, info: .default), budget: &budget)

        var checker = LeanChecker(env: env, budget: budget)
        #expect(try checker.isDefEq(etaF, constF))
        #expect(try !checker.isDefEq(prop, type0))
    }
}
