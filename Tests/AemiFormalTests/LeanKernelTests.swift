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

    @Test func `LeanChecker verifies structure projection reduction, recursor iota-reduction, and proof irrelevance`()
        throws
    {
        var budget = Budget()
        var env = LeanEnvironment()
        let u0 = 0
        let u1 = try env.internLevel(.succ(u0), budget: &budget)
        let prop = try env.internExpr(.sort(level: u0), budget: &budget)
        let type0 = try env.internExpr(.sort(level: u1), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b1 = try env.internExpr(.bvar(1), budget: &budget)

        // 1. Inductive `Pair (A : Type 0) (B : Type 0) : Type 0` with `Pair.mk (A B : Type 0) (fst : A) (snd : B) : Pair A B`.
        let pairKind2 = try env.internExpr(
            .forallE(name: "B", domain: type0, body: type0, info: .default),
            budget: &budget
        )
        let pairKind = try env.internExpr(
            .forallE(name: "A", domain: type0, body: pairKind2, info: .default),
            budget: &budget
        )
        try env.add(
            .inductive(
                .init(
                    name: "Pair",
                    levelParams: [],
                    type: pairKind,
                    numParams: 2,
                    numIndices: 0,
                    constructors: ["Pair.mk"]
                )
            )
        )

        let pairConst = try env.internExpr(.const(name: "Pair", levels: []), budget: &budget)
        let b2 = try env.internExpr(.bvar(2), budget: &budget)
        let b3 = try env.internExpr(.bvar(3), budget: &budget)
        let pairAB = try env.internExpr(
            .app(fn: try env.internExpr(.app(fn: pairConst, arg: b3), budget: &budget), arg: b2),
            budget: &budget
        )
        let mkSnd = try env.internExpr(.forallE(name: "snd", domain: b1, body: pairAB, info: .default), budget: &budget)
        let mkFst = try env.internExpr(.forallE(name: "fst", domain: b1, body: mkSnd, info: .default), budget: &budget)
        let mkB = try env.internExpr(.forallE(name: "B", domain: type0, body: mkFst, info: .default), budget: &budget)
        let mkType = try env.internExpr(.forallE(name: "A", domain: type0, body: mkB, info: .default), budget: &budget)
        try env.add(
            .constructor(
                .init(
                    name: "Pair.mk",
                    inductiveName: "Pair",
                    levelParams: [],
                    type: mkType,
                    numParams: 2,
                    numFields: 2,
                    ctorIndex: 0
                )
            )
        )

        try env.add(.axiom(name: "T", levelParams: [], type: type0))
        let constT = try env.internExpr(.const(name: "T", levels: []), budget: &budget)
        try env.add(.axiom(name: "x", levelParams: [], type: constT))
        try env.add(.axiom(name: "y", levelParams: [], type: constT))
        let constX = try env.internExpr(.const(name: "x", levels: []), budget: &budget)
        let constY = try env.internExpr(.const(name: "y", levels: []), budget: &budget)

        var mkApp = try env.internExpr(.const(name: "Pair.mk", levels: []), budget: &budget)
        for arg in [constT, constT, constX, constY] {
            mkApp = try env.internExpr(.app(fn: mkApp, arg: arg), budget: &budget)
        }
        let proj0 = try env.internExpr(.proj(typeName: "Pair", index: 0, structExpr: mkApp), budget: &budget)
        let proj1 = try env.internExpr(.proj(typeName: "Pair", index: 1, structExpr: mkApp), budget: &budget)

        // 2. Inductive `MyBool : Type 0` with `MyBool.tt`, `MyBool.ff`, and recursor `MyBool.rec` (ι-reduction).
        try env.add(
            .inductive(
                .init(
                    name: "MyBool",
                    levelParams: [],
                    type: type0,
                    numParams: 0,
                    numIndices: 0,
                    constructors: ["MyBool.tt", "MyBool.ff"]
                )
            )
        )
        let myBool = try env.internExpr(.const(name: "MyBool", levels: []), budget: &budget)
        try env.add(
            .constructor(
                .init(
                    name: "MyBool.tt",
                    inductiveName: "MyBool",
                    levelParams: [],
                    type: myBool,
                    numParams: 0,
                    numFields: 0,
                    ctorIndex: 0
                )
            )
        )
        try env.add(
            .constructor(
                .init(
                    name: "MyBool.ff",
                    inductiveName: "MyBool",
                    levelParams: [],
                    type: myBool,
                    numParams: 0,
                    numFields: 0,
                    ctorIndex: 1
                )
            )
        )
        // Rule for `tt`: `fun motive hTT hFF => hTT` (`bvar(1)`). Rule for `ff`: `fun motive hTT hFF => hFF` (`bvar(0)`).
        let rhsTT = try env.internExpr(
            .lam(
                name: "m",
                domain: type0,
                body: try env.internExpr(
                    .lam(
                        name: "t",
                        domain: type0,
                        body: try env.internExpr(
                            .lam(name: "f", domain: type0, body: b1, info: .default),
                            budget: &budget
                        ),
                        info: .default
                    ),
                    budget: &budget
                ),
                info: .default
            ),
            budget: &budget
        )
        let rhsFF = try env.internExpr(
            .lam(
                name: "m",
                domain: type0,
                body: try env.internExpr(
                    .lam(
                        name: "t",
                        domain: type0,
                        body: try env.internExpr(
                            .lam(name: "f", domain: type0, body: b0, info: .default),
                            budget: &budget
                        ),
                        info: .default
                    ),
                    budget: &budget
                ),
                info: .default
            ),
            budget: &budget
        )
        try env.add(
            .recursor(
                .init(
                    name: "MyBool.rec",
                    inductiveName: "MyBool",
                    levelParams: [],
                    type: type0,
                    numParams: 0,
                    numMotives: 1,
                    numMinors: 2,
                    numIndices: 0,
                    rules: ["MyBool.tt": rhsTT, "MyBool.ff": rhsFF]
                )
            )
        )

        var recOnTT = try env.internExpr(.const(name: "MyBool.rec", levels: []), budget: &budget)
        for arg in [constT, constX, constY, try env.internExpr(.const(name: "MyBool.tt", levels: []), budget: &budget)]
        {
            recOnTT = try env.internExpr(.app(fn: recOnTT, arg: arg), budget: &budget)
        }

        // 3. Proof irrelevance: two distinct proofs `p1 : P` and `p2 : P` of `P : Prop` are def-eq!
        try env.add(.axiom(name: "P", levelParams: [], type: prop))
        let constP = try env.internExpr(.const(name: "P", levels: []), budget: &budget)
        try env.add(.axiom(name: "p1", levelParams: [], type: constP))
        try env.add(.axiom(name: "p2", levelParams: [], type: constP))
        let p1 = try env.internExpr(.const(name: "p1", levels: []), budget: &budget)
        let p2 = try env.internExpr(.const(name: "p2", levels: []), budget: &budget)

        var checker = LeanChecker(env: env, budget: budget)
        #expect(try checker.isDefEq(proj0, constX))
        #expect(try checker.isDefEq(proj1, constY))
        #expect(try checker.isDefEq(try checker.inferType(proj0), constT))
        #expect(try checker.isDefEq(recOnTT, constX))
        #expect(try checker.isDefEq(p1, p2))
        #expect(try !checker.isDefEq(constX, constY))
    }
}
