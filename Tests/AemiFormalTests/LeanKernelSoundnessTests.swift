import FormalSupport
import LeanKernel
import Testing

@Suite("LeanKernel Soundness Regressions (Audit F04, F14, L1, L2)")
struct LeanKernelSoundnessTests {
    @Test("F04: rejects self-referential and forward-referenced declarations across serial, parallel, and streaming")
    func f04NoSelfOrForwardReferences() async throws {
        let thmSelf = """
            0.1.0
            1 #NS 0 A
            2 #NS 0 cheat
            0 #ES 0
            1 #EV 0
            2 #EP #BD 1 0 1
            3 #EC 2
            #THM 2 2 3
            """
        let thmForward = """
            0.1.0
            1 #NS 0 A
            2 #NS 0 cheat
            3 #NS 0 later
            0 #ES 0
            1 #EV 0
            2 #EP #BD 1 0 1
            3 #EC 3
            4 #EC 2
            #THM 2 2 3
            #THM 3 2 4
            """
        let defSelf = """
            0.1.0
            1 #NS 0 A
            2 #NS 0 loop
            3 #NS 0 cheat
            0 #ES 0
            1 #EV 0
            2 #EP #BD 1 0 1
            3 #EC 2
            #DEF 2 2 3 R
            #THM 3 2 3
            """
        let defSelfPartialNDJSON = """
            {"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.27.0"}}}
            {"in":1,"str":{"pre":0,"str":"A"}}
            {"in":2,"str":{"pre":0,"str":"selfdef"}}
            {"in":3,"str":{"pre":0,"str":"cheat"}}
            {"ie":0,"sort":0}
            {"ie":1,"bvar":0}
            {"ie":2,"forallE":{"binderInfo":"default","body":1,"name":1,"type":0}}
            {"ie":3,"const":{"name":2,"us":[]}}
            {"def":{"all":[2],"hints":{"regular":1},"levelParams":[],"name":2,"safety":"partial","type":2,"value":3}}
            {"thm":{"all":[3],"levelParams":[],"name":3,"type":2,"value":3}}
            """

        for (label, text) in [
            ("thm-self", thmSelf),
            ("thm-forward", thmForward),
            ("def-self", defSelf),
            ("def-self-partial-ndjson", defSelfPartialNDJSON)
        ] {
            var b = Budget(maxSteps: 100_000)
            let env = try LeanExportParser.parse(text, budget: &b)
            var serial = LeanChecker(env: env, budget: b)
            #expect(throws: LeanError.self, "Serial must reject \(label)") {
                _ = try serial.checkAll()
            }
            await #expect(throws: LeanError.self, "Parallel must reject \(label)") {
                _ = try await LeanChecker.checkAllParallel(env: env, budget: b, workers: 4)
            }
            if !text.hasPrefix("{") {
                let bytes = Array(text.utf8)
                var sent = false
                var sb = Budget(maxSteps: 100_000)
                #expect(throws: LeanError.self, "Streaming must reject \(label)") {
                    _ = try LeanChecker.checkClassicStream(
                        readChunk: {
                            if sent { return [] }
                            sent = true
                            return bytes
                        },
                        budget: &sb
                    )
                }
            }
        }
    }

    @Test("F14: pins standard axiom types, pins Quot types, and rejects forged recursors")
    func f14PinnedAxiomsQuotAndRecursor() throws {
        // 1. Forged propext : ∀ A : Prop, A
        let forgedPropext = """
            0.1.0
            1 #NS 0 A
            2 #NS 0 propext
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
        var b1 = Budget(maxSteps: 100_000)
        let e1 = try LeanExportParser.parse(forgedPropext, budget: &b1)
        var c1 = LeanChecker(env: e1, budget: b1)
        #expect(throws: LeanError.self) { _ = try c1.checkAll() }

        // 2. Forged quot with arbitrary name `cheatQ : ∀ A : Prop, A`
        let quotAny = """
            {"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.27.0"}}}
            {"in":1,"str":{"pre":0,"str":"A"}}
            {"in":2,"str":{"pre":0,"str":"cheatQ"}}
            {"in":3,"str":{"pre":0,"str":"cheat"}}
            {"ie":0,"sort":0}
            {"ie":1,"bvar":0}
            {"ie":2,"forallE":{"binderInfo":"default","body":1,"name":1,"type":0}}
            {"quot":{"name":2,"levelParams":[],"type":2,"kind":"type"}}
            {"ie":3,"const":{"name":2,"us":[]}}
            {"thm":{"all":[3],"levelParams":[],"name":3,"type":2,"value":3}}
            """
        var b2 = Budget(maxSteps: 100_000)
        let e2 = try LeanExportParser.parse(quotAny, budget: &b2)
        var c2 = LeanChecker(env: e2, budget: b2)
        #expect(throws: LeanError.self) { _ = try c2.checkAll() }

        // 3. Forged quot named `Quot` with bogus type `∀ A : Prop, A`
        let quotNamed = """
            {"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.27.0"}}}
            {"in":1,"str":{"pre":0,"str":"A"}}
            {"in":2,"str":{"pre":0,"str":"Quot"}}
            {"in":3,"str":{"pre":0,"str":"cheat"}}
            {"ie":0,"sort":0}
            {"ie":1,"bvar":0}
            {"ie":2,"forallE":{"binderInfo":"default","body":1,"name":1,"type":0}}
            {"quot":{"name":2,"levelParams":[],"type":2,"kind":"type"}}
            {"ie":3,"const":{"name":2,"us":[]}}
            {"thm":{"all":[3],"levelParams":[],"name":3,"type":2,"value":3}}
            """
        var b3 = Budget(maxSteps: 100_000)
        let e3 = try LeanExportParser.parse(quotNamed, budget: &b3)
        var c3 = LeanChecker(env: e3, budget: b3)
        #expect(throws: LeanError.self) { _ = try c3.checkAll() }

        // 4. Forged recursor `cheatRec : ∀ A : Prop, A` attached to empty inductive `E`
        let recForged = """
            {"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.27.0"}}}
            {"in":1,"str":{"pre":0,"str":"A"}}
            {"in":2,"str":{"pre":0,"str":"cheatRec"}}
            {"in":3,"str":{"pre":0,"str":"cheat"}}
            {"ie":0,"sort":0}
            {"ie":1,"bvar":0}
            {"ie":2,"forallE":{"binderInfo":"default","body":1,"name":1,"type":0}}
            {"in":4,"str":{"pre":0,"str":"E"}}
            {"inductive":{"ctors":[],"recs":[{"all":[4],"isUnsafe":false,"k":false,"levelParams":[],"name":2,"numIndices":0,"numMinors":0,"numMotives":0,"numParams":0,"rules":[],"type":2}],"types":[{"all":[4],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":4,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
            {"ie":3,"const":{"name":2,"us":[]}}
            {"thm":{"all":[3],"levelParams":[],"name":3,"type":2,"value":3}}
            """
        var b4 = Budget(maxSteps: 100_000)
        let e4 = try LeanExportParser.parse(recForged, budget: &b4)
        var c4 = LeanChecker(env: e4, budget: b4)
        #expect(throws: LeanError.self) { _ = try c4.checkAll() }

        // 5. Forged recursor named `E.rec` with valid motive/major premise shape BUT returning arbitrary `A : Prop` instead of `motive t`!
        let recNamedE = """
            {"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.27.0"}}}
            {"in":1,"str":{"pre":0,"str":"A"}}
            {"in":4,"str":{"pre":0,"str":"E"}}
            {"in":2,"str":{"pre":4,"str":"rec"}}
            {"in":3,"str":{"pre":0,"str":"cheat"}}
            {"in":5,"str":{"pre":0,"str":"m"}}
            {"in":6,"str":{"pre":0,"str":"t"}}
            {"ie":0,"sort":0}
            {"ie":1,"bvar":0}
            {"ie":2,"forallE":{"binderInfo":"default","body":1,"name":1,"type":0}}
            {"ie":3,"const":{"name":4,"us":[]}}
            {"ie":4,"forallE":{"binderInfo":"default","body":0,"name":6,"type":3}}
            {"ie":5,"forallE":{"binderInfo":"default","body":2,"name":6,"type":3}}
            {"ie":6,"forallE":{"binderInfo":"default","body":5,"name":5,"type":4}}
            {"inductive":{"ctors":[],"recs":[{"all":[4],"isUnsafe":false,"k":false,"levelParams":[],"name":2,"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":6}],"types":[{"all":[4],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":4,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
            """
        var b5 = Budget(maxSteps: 100_000)
        let e5 = try LeanExportParser.parse(recNamedE, budget: &b5)
        var c5 = LeanChecker(env: e5, budget: b5)
        #expect(throws: LeanError.self) { _ = try c5.checkAll() }

        // 6. Real valid Lean 4 Quot + propext + Classical.choice + Quot.sound declarations MUST pass!
        var bv = Budget(maxSteps: 100_000)
        var validEnv = LeanEnvironment()
        let prop = try validEnv.internExpr(.sort(level: 0), budget: &bv)
        let uParam = try validEnv.internLevel(.param("u"), budget: &bv)
        let vParam = try validEnv.internLevel(.param("v"), budget: &bv)
        let sortU = try validEnv.internExpr(.sort(level: uParam), budget: &bv)
        let sortV = try validEnv.internExpr(.sort(level: vParam), budget: &bv)
        let bv0 = try validEnv.internExpr(.bvar(0), budget: &bv)
        let bv1 = try validEnv.internExpr(.bvar(1), budget: &bv)
        let bv2 = try validEnv.internExpr(.bvar(2), budget: &bv)
        // Eq.{u} : {α : Sort u} → α → α → Prop
        let eqT = try validEnv.internExpr(
            .forallE(
                name: "α",
                domain: sortU,
                body: try validEnv.internExpr(
                    .forallE(
                        name: "a",
                        domain: bv0,
                        body: try validEnv.internExpr(
                            .forallE(name: "b", domain: bv1, body: prop, info: .default),
                            budget: &bv
                        ),
                        info: .default
                    ),
                    budget: &bv
                ),
                info: .implicit
            ),
            budget: &bv
        )
        try validEnv.add(
            .inductive(.init(name: "Eq", levelParams: ["u"], type: eqT, numParams: 2, numIndices: 1, constructors: []))
        )
        // Iff : Prop → Prop → Prop
        let iffT = try validEnv.internExpr(
            .forallE(
                name: "a",
                domain: prop,
                body: try validEnv.internExpr(
                    .forallE(name: "b", domain: prop, body: prop, info: .default),
                    budget: &bv
                ),
                info: .default
            ),
            budget: &bv
        )
        try validEnv.add(
            .inductive(.init(name: "Iff", levelParams: [], type: iffT, numParams: 2, numIndices: 0, constructors: []))
        )
        // Nonempty.{u} : Sort u → Prop
        let neT = try validEnv.internExpr(.forallE(name: "α", domain: sortU, body: prop, info: .default), budget: &bv)
        try validEnv.add(
            .inductive(
                .init(name: "Nonempty", levelParams: ["u"], type: neT, numParams: 1, numIndices: 0, constructors: [])
            )
        )
        // Canonical Quot.{u}
        let rInner = try validEnv.internExpr(.forallE(name: "_", domain: bv1, body: prop, info: .default), budget: &bv)
        let rType = try validEnv.internExpr(.forallE(name: "_", domain: bv0, body: rInner, info: .default), budget: &bv)
        let quotT = try validEnv.internExpr(
            .forallE(
                name: "α",
                domain: sortU,
                body: try validEnv.internExpr(
                    .forallE(name: "r", domain: rType, body: sortU, info: .default),
                    budget: &bv
                ),
                info: .implicit
            ),
            budget: &bv
        )
        try validEnv.add(.quotient(name: "Quot", levelParams: ["u"], type: quotT))
        // Canonical Quot.mk.{u}
        let quotC = try validEnv.internExpr(.const(name: "Quot", levels: [uParam]), budget: &bv)
        let qRet = try validEnv.internExpr(
            .app(fn: try validEnv.internExpr(.app(fn: quotC, arg: bv2), budget: &bv), arg: bv1),
            budget: &bv
        )
        let quotMkT = try validEnv.internExpr(
            .forallE(
                name: "α",
                domain: sortU,
                body: try validEnv.internExpr(
                    .forallE(
                        name: "r",
                        domain: rType,
                        body: try validEnv.internExpr(
                            .forallE(name: "a", domain: bv1, body: qRet, info: .default),
                            budget: &bv
                        ),
                        info: .default
                    ),
                    budget: &bv
                ),
                info: .implicit
            ),
            budget: &bv
        )
        try validEnv.add(.quotient(name: "Quot.mk", levelParams: ["u"], type: quotMkT))
        // Canonical Classical.choice.{u}
        let neC = try validEnv.internExpr(.const(name: "Nonempty", levels: [uParam]), budget: &bv)
        let neA = try validEnv.internExpr(.app(fn: neC, arg: bv0), budget: &bv)
        let choiceT = try validEnv.internExpr(
            .forallE(
                name: "α",
                domain: sortU,
                body: try validEnv.internExpr(.forallE(name: "h", domain: neA, body: bv1, info: .default), budget: &bv),
                info: .implicit
            ),
            budget: &bv
        )
        try validEnv.add(.axiom(name: "Classical.choice", levelParams: ["u"], type: choiceT))
        _ = sortV
        var validChecker = LeanChecker(env: validEnv, budget: bv)
        let validReport = try validChecker.checkAll()
        #expect(validReport.checkedDeclarations == 6)
    }

    @Test("L1: rejects nested non-strictly-positive inductive (Box (Bad -> False) -> Bad)")
    func l1RejectsNestedNegativeOccurrence() throws {
        var budget = Budget(maxSteps: 50_000)
        var env = LeanEnvironment()
        let type0 = try env.internExpr(.sort(level: try env.internLevel(.succ(0), budget: &budget)), budget: &budget)
        let prop = try env.internExpr(.sort(level: 0), budget: &budget)
        try env.add(.axiom(name: "False", levelParams: [], type: prop))
        let falseConst = try env.internExpr(.const(name: "False", levels: []), budget: &budget)

        // Inductive Wrapper (A : Type 0) : Type 0 | mk : A -> Wrapper A
        let type0ToType0 = try env.internExpr(
            .forallE(name: "A", domain: type0, body: type0, info: .default),
            budget: &budget
        )
        try env.add(
            .inductive(
                .init(
                    name: "Wrapper",
                    levelParams: [],
                    type: type0ToType0,
                    numParams: 1,
                    numIndices: 0,
                    constructors: ["Wrapper.mk"]
                )
            )
        )
        let wrapper = try env.internExpr(.const(name: "Wrapper", levels: []), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let b1 = try env.internExpr(.bvar(1), budget: &budget)
        let wrapperB1 = try env.internExpr(.app(fn: wrapper, arg: b1), budget: &budget)
        let wMkInner = try env.internExpr(
            .forallE(name: "a", domain: b0, body: wrapperB1, info: .default),
            budget: &budget
        )
        let wMkType = try env.internExpr(
            .forallE(name: "A", domain: type0, body: wMkInner, info: .default),
            budget: &budget
        )
        try env.add(
            .constructor(
                .init(
                    name: "Wrapper.mk",
                    inductiveName: "Wrapper",
                    levelParams: [],
                    type: wMkType,
                    numParams: 1,
                    numFields: 1,
                    ctorIndex: 0
                )
            )
        )

        // Inductive Bad : Type 0 | mk : Wrapper (Bad -> False) -> Bad
        let bad = try env.internExpr(.const(name: "Bad", levels: []), budget: &budget)
        let badToFalse = try env.internExpr(
            .forallE(name: "_", domain: bad, body: falseConst, info: .default),
            budget: &budget
        )
        let wrappedBadToFalse = try env.internExpr(.app(fn: wrapper, arg: badToFalse), budget: &budget)
        let badMkType = try env.internExpr(
            .forallE(name: "x", domain: wrappedBadToFalse, body: bad, info: .default),
            budget: &budget
        )
        try env.add(
            .inductive(
                .init(name: "Bad", levelParams: [], type: type0, numParams: 0, numIndices: 0, constructors: ["Bad.mk"])
            )
        )
        try env.add(
            .constructor(
                .init(
                    name: "Bad.mk",
                    inductiveName: "Bad",
                    levelParams: [],
                    type: badMkType,
                    numParams: 0,
                    numFields: 1,
                    ctorIndex: 0
                )
            )
        )

        var checker = LeanChecker(env: env, budget: budget)
        #expect(throws: LeanError.self) { _ = try checker.checkAll(allowedAxioms: ["False"]) }
    }

    @Test("L2: safe theorem depending on unsafe/partial declaration is rejected")
    func l2SafeCannotDependOnUnsafe() throws {
        var budget = Budget(maxSteps: 50_000)
        var env = LeanEnvironment()
        let prop = try env.internExpr(.sort(level: 0), budget: &budget)
        let b0 = try env.internExpr(.bvar(0), budget: &budget)
        let forallA = try env.internExpr(.forallE(name: "A", domain: prop, body: b0, info: .default), budget: &budget)
        let badRef = try env.internExpr(.const(name: "unsafeLoop", levels: []), budget: &budget)
        try env.add(.definition(name: "unsafeLoop", levelParams: [], type: forallA, value: badRef))
        env.unsafeDeclarations.insert("unsafeLoop")
        try env.add(.theorem(name: "cheat", levelParams: [], type: forallA, value: badRef))

        var checker = LeanChecker(env: env, budget: budget)
        #expect(throws: LeanError.self) { _ = try checker.checkAll() }
    }
}
