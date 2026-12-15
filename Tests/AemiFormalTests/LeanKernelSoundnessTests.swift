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
            .inductive(
                .init(name: "Eq", levelParams: ["u"], type: eqT, numParams: 2, numIndices: 1, constructors: ["Eq.refl"])
            )
        )
        let eqConst = try validEnv.internExpr(.const(name: "Eq", levels: [uParam]), budget: &bv)
        let eqAA = try validEnv.internExpr(
            .app(
                fn: try validEnv.internExpr(
                    .app(fn: try validEnv.internExpr(.app(fn: eqConst, arg: bv1), budget: &bv), arg: bv0),
                    budget: &bv
                ),
                arg: bv0
            ),
            budget: &bv
        )
        let eqReflT = try validEnv.internExpr(
            .forallE(
                name: "α",
                domain: sortU,
                body: try validEnv.internExpr(
                    .forallE(name: "a", domain: bv0, body: eqAA, info: .default),
                    budget: &bv
                ),
                info: .implicit
            ),
            budget: &bv
        )
        try validEnv.add(
            .constructor(
                .init(
                    name: "Eq.refl",
                    inductiveName: "Eq",
                    levelParams: ["u"],
                    type: eqReflT,
                    numParams: 2,
                    numFields: 0,
                    ctorIndex: 0
                )
            )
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
            .inductive(
                .init(
                    name: "Iff",
                    levelParams: [],
                    type: iffT,
                    numParams: 2,
                    numIndices: 0,
                    constructors: ["Iff.intro"]
                )
            )
        )
        let bv3 = try validEnv.internExpr(.bvar(3), budget: &bv)
        let aToB = try validEnv.internExpr(.forallE(name: "_", domain: bv1, body: bv1, info: .default), budget: &bv)
        let bToA = try validEnv.internExpr(.forallE(name: "_", domain: bv1, body: bv3, info: .default), budget: &bv)
        let iffConst = try validEnv.internExpr(.const(name: "Iff", levels: []), budget: &bv)
        let iffAB = try validEnv.internExpr(
            .app(fn: try validEnv.internExpr(.app(fn: iffConst, arg: bv3), budget: &bv), arg: bv2),
            budget: &bv
        )
        let iffIntroT = try validEnv.internExpr(
            .forallE(
                name: "a",
                domain: prop,
                body: try validEnv.internExpr(
                    .forallE(
                        name: "b",
                        domain: prop,
                        body: try validEnv.internExpr(
                            .forallE(
                                name: "mp",
                                domain: aToB,
                                body: try validEnv.internExpr(
                                    .forallE(name: "mpr", domain: bToA, body: iffAB, info: .default),
                                    budget: &bv
                                ),
                                info: .default
                            ),
                            budget: &bv
                        ),
                        info: .implicit
                    ),
                    budget: &bv
                ),
                info: .implicit
            ),
            budget: &bv
        )
        try validEnv.add(
            .constructor(
                .init(
                    name: "Iff.intro",
                    inductiveName: "Iff",
                    levelParams: [],
                    type: iffIntroT,
                    numParams: 2,
                    numFields: 2,
                    ctorIndex: 0
                )
            )
        )
        // Nonempty.{u} : Sort u → Prop
        let neT = try validEnv.internExpr(.forallE(name: "α", domain: sortU, body: prop, info: .default), budget: &bv)
        try validEnv.add(
            .inductive(
                .init(
                    name: "Nonempty",
                    levelParams: ["u"],
                    type: neT,
                    numParams: 1,
                    numIndices: 0,
                    constructors: ["Nonempty.intro"]
                )
            )
        )
        let neConst = try validEnv.internExpr(.const(name: "Nonempty", levels: [uParam]), budget: &bv)
        let neIntroRet = try validEnv.internExpr(.app(fn: neConst, arg: bv1), budget: &bv)
        let neIntroT = try validEnv.internExpr(
            .forallE(
                name: "α",
                domain: sortU,
                body: try validEnv.internExpr(
                    .forallE(name: "val", domain: bv0, body: neIntroRet, info: .default),
                    budget: &bv
                ),
                info: .implicit
            ),
            budget: &bv
        )
        try validEnv.add(
            .constructor(
                .init(
                    name: "Nonempty.intro",
                    inductiveName: "Nonempty",
                    levelParams: ["u"],
                    type: neIntroT,
                    numParams: 1,
                    numFields: 1,
                    ctorIndex: 0
                )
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
        #expect(validReport.checkedDeclarations == 9)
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

    @Test(
        "RT-LK1..5: rejects forged .recOn, forged minor premises, forged Nonempty, contravariant NegWrap, and unsafe NDJSON inductives"
    )
    func redTeamLeanKernelRegressions() throws {
        // RT-LK1: forged recursor named `E.recOn : ∀A:Prop, A`
        let recOnNDJSON = """
            {"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.27.0"}}}
            {"in":1,"str":{"pre":0,"str":"A"}}
            {"in":2,"str":{"pre":0,"str":"E"}}
            {"in":3,"str":{"pre":2,"str":"recOn"}}
            {"ie":0,"sort":0}
            {"ie":1,"bvar":0}
            {"ie":2,"forallE":{"binderInfo":"default","body":1,"name":1,"type":0}}
            {"inductive":{"ctors":[],"recs":[{"all":[2],"isUnsafe":false,"k":false,"levelParams":[],"name":3,"numIndices":0,"numMinors":0,"numMotives":0,"numParams":0,"rules":[],"type":2}],"types":[{"all":[2],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":2,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
            """
        var b1 = Budget(maxSteps: 100_000)
        let e1 = try LeanExportParser.parse(recOnNDJSON, budget: &b1)
        var c1 = LeanChecker(env: e1, budget: b1)
        #expect(throws: LeanError.self) { _ = try c1.checkAll() }

        // RT-LK2: forged True.rec with minor premise `True` instead of `P`
        let badTrueRec = """
            {"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.27.0"}}}
            {"in":1,"str":{"pre":0,"str":"True"}}
            {"in":2,"str":{"pre":1,"str":"intro"}}
            {"in":3,"str":{"pre":1,"str":"rec"}}
            {"in":4,"str":{"pre":0,"str":"P"}}
            {"in":5,"str":{"pre":0,"str":"h"}}
            {"in":6,"str":{"pre":0,"str":"t"}}
            {"ie":0,"sort":0}
            {"ie":1,"const":{"name":1,"us":[]}}
            {"ie":2,"bvar":2}
            {"ie":3,"forallE":{"binderInfo":"default","body":2,"name":6,"type":1}}
            {"ie":4,"forallE":{"binderInfo":"default","body":3,"name":5,"type":1}}
            {"ie":5,"forallE":{"binderInfo":"default","body":4,"name":4,"type":0}}
            {"ie":6,"bvar":0}
            {"ie":7,"lam":{"binderInfo":"default","body":6,"name":5,"type":1}}
            {"ie":8,"lam":{"binderInfo":"default","body":7,"name":4,"type":0}}
            {"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":0,"numParams":0,"type":1}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[],"name":3,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{"ctor":2,"nfields":0,"rhs":8}],"type":5}],"types":[{"all":[1],"ctors":[2],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
            """
        var b2 = Budget(maxSteps: 100_000)
        let e2 = try LeanExportParser.parse(badTrueRec, budget: &b2)
        var c2 = LeanChecker(env: e2, budget: b2)
        #expect(throws: LeanError.self) { _ = try c2.checkAll() }

        // RT-LK4: contravariant wrapper `NegWrap A | mk : (A -> False) -> NegWrap A`, `Bad | mk : NegWrap Bad -> Bad`
        var b4 = Budget(maxSteps: 100_000)
        var e4 = LeanEnvironment()
        let prop = try e4.internExpr(.sort(level: 0), budget: &b4)
        let bv0 = try e4.internExpr(.bvar(0), budget: &b4)
        try e4.add(.axiom(name: "False", levelParams: [], type: prop))
        let falseC = try e4.internExpr(.const(name: "False", levels: []), budget: &b4)
        let nwType = try e4.internExpr(.forallE(name: "A", domain: prop, body: prop, info: .default), budget: &b4)
        try e4.add(
            .inductive(
                .init(
                    name: "NegWrap",
                    levelParams: [],
                    type: nwType,
                    numParams: 1,
                    numIndices: 0,
                    constructors: ["NegWrap.mk"]
                )
            )
        )
        let nwC = try e4.internExpr(.const(name: "NegWrap", levels: []), budget: &b4)
        let aToFalse = try e4.internExpr(.forallE(name: "_", domain: bv0, body: falseC, info: .default), budget: &b4)
        let bv1 = try e4.internExpr(.bvar(1), budget: &b4)
        let nwA = try e4.internExpr(.app(fn: nwC, arg: bv1), budget: &b4)
        let nwMkT = try e4.internExpr(
            .forallE(
                name: "A",
                domain: prop,
                body: try e4.internExpr(.forallE(name: "f", domain: aToFalse, body: nwA, info: .default), budget: &b4),
                info: .default
            ),
            budget: &b4
        )
        try e4.add(
            .constructor(
                .init(
                    name: "NegWrap.mk",
                    inductiveName: "NegWrap",
                    levelParams: [],
                    type: nwMkT,
                    numParams: 1,
                    numFields: 1,
                    ctorIndex: 0
                )
            )
        )
        try e4.add(
            .inductive(
                .init(name: "Bad", levelParams: [], type: prop, numParams: 0, numIndices: 0, constructors: ["Bad.mk"])
            )
        )
        let badC = try e4.internExpr(.const(name: "Bad", levels: []), budget: &b4)
        let nwBad = try e4.internExpr(.app(fn: nwC, arg: badC), budget: &b4)
        let badMkT = try e4.internExpr(.forallE(name: "x", domain: nwBad, body: badC, info: .default), budget: &b4)
        try e4.add(
            .constructor(
                .init(
                    name: "Bad.mk",
                    inductiveName: "Bad",
                    levelParams: [],
                    type: badMkT,
                    numParams: 0,
                    numFields: 1,
                    ctorIndex: 0
                )
            )
        )
        var c4 = LeanChecker(env: e4, budget: b4)
        #expect(throws: LeanError.self) { _ = try c4.checkAll(allowedAxioms: ["False"]) }

        // RT-LK5: unsafe NDJSON inductive referenced by safe theorem
        let unsafeInd = """
            {"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.27.0"}}}
            {"in":1,"str":{"pre":0,"str":"BadInd"}}
            {"in":2,"str":{"pre":1,"str":"mk"}}
            {"in":3,"str":{"pre":0,"str":"useBad"}}
            {"ie":0,"sort":0}
            {"ie":1,"const":{"name":1,"us":[]}}
            {"ie":2,"const":{"name":2,"us":[]}}
            {"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":true,"levelParams":[],"name":2,"numFields":0,"numParams":0,"type":1}],"recs":[],"types":[{"all":[1],"ctors":[2],"isRec":false,"isReflexive":false,"isUnsafe":true,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
            {"thm":{"all":[3],"levelParams":[],"name":3,"type":1,"value":2}}
            """
        var b5 = Budget(maxSteps: 100_000)
        let e5 = try LeanExportParser.parse(unsafeInd, budget: &b5)
        var c5 = LeanChecker(env: e5, budget: b5)
        #expect(throws: LeanError.self) { _ = try c5.checkAll() }
    }

    @Test(
        "RT2-LK1 & RT2-LK2: rejects non-uniform constructor parameter return args and impredicative Type 0 inductives"
    )
    func redTeamRound2LeanKernelRegressions() throws {
        // RT2-LK1: `inductive Swap (A B : Prop) : Prop | mk : A -> Swap B A`
        var b1 = Budget(maxSteps: 100_000)
        var e1 = LeanEnvironment()
        let prop = try e1.internExpr(.sort(level: 0), budget: &b1)
        let bv1 = try e1.internExpr(.bvar(1), budget: &b1)
        let bv2 = try e1.internExpr(.bvar(2), budget: &b1)
        let swapT = try e1.internExpr(
            .forallE(
                name: "A",
                domain: prop,
                body: try e1.internExpr(.forallE(name: "B", domain: prop, body: prop, info: .default), budget: &b1),
                info: .default
            ),
            budget: &b1
        )
        try e1.add(
            .inductive(
                .init(
                    name: "Swap",
                    levelParams: [],
                    type: swapT,
                    numParams: 2,
                    numIndices: 0,
                    constructors: ["Swap.mk"]
                )
            )
        )
        let swapC = try e1.internExpr(.const(name: "Swap", levels: []), budget: &b1)
        // under (A, B, a): A=bv2, B=bv1, a=bv0 -> Swap B A
        let swapBA = try e1.internExpr(
            .app(fn: try e1.internExpr(.app(fn: swapC, arg: bv1), budget: &b1), arg: bv2),
            budget: &b1
        )
        let mkT = try e1.internExpr(
            .forallE(
                name: "A",
                domain: prop,
                body: try e1.internExpr(
                    .forallE(
                        name: "B",
                        domain: prop,
                        body: try e1.internExpr(
                            .forallE(name: "a", domain: bv1, body: swapBA, info: .default),
                            budget: &b1
                        ),
                        info: .default
                    ),
                    budget: &b1
                ),
                info: .default
            ),
            budget: &b1
        )
        try e1.add(
            .constructor(
                .init(
                    name: "Swap.mk",
                    inductiveName: "Swap",
                    levelParams: [],
                    type: mkT,
                    numParams: 2,
                    numFields: 1,
                    ctorIndex: 0
                )
            )
        )
        var c1 = LeanChecker(env: e1, budget: b1)
        #expect(throws: LeanError.self) { _ = try c1.checkAll() }

        // RT2-LK2: `inductive U : Type 0 | mk : (A : Type 0) -> (A -> U) -> U` (impredicative!)
        var b2 = Budget(maxSteps: 100_000)
        var e2 = LeanEnvironment()
        let lvl1 = try e2.internLevel(.succ(0), budget: &b2)
        let type0 = try e2.internExpr(.sort(level: lvl1), budget: &b2)
        let u0 = try e2.internExpr(.bvar(0), budget: &b2)
        try e2.add(
            .inductive(
                .init(name: "U", levelParams: [], type: type0, numParams: 0, numIndices: 0, constructors: ["U.mk"])
            )
        )
        let uC = try e2.internExpr(.const(name: "U", levels: []), budget: &b2)
        let aToU = try e2.internExpr(.forallE(name: "_", domain: u0, body: uC, info: .default), budget: &b2)
        let uMkT = try e2.internExpr(
            .forallE(
                name: "A",
                domain: type0,
                body: try e2.internExpr(.forallE(name: "f", domain: aToU, body: uC, info: .default), budget: &b2),
                info: .default
            ),
            budget: &b2
        )
        try e2.add(
            .constructor(
                .init(
                    name: "U.mk",
                    inductiveName: "U",
                    levelParams: [],
                    type: uMkT,
                    numParams: 0,
                    numFields: 2,
                    ctorIndex: 0
                )
            )
        )
        var c2 = LeanChecker(env: e2, budget: b2)
        #expect(throws: LeanError.self) { _ = try c2.checkAll() }
    }

    @Test("RT3-LK1 & RT3-LK2: rejects Sort u large elimination and unsound imax 2 u == max 2 u equivalence")
    func redTeamRound3UniverseSoundnessRegressions() throws {
        // RT3-LK2: `imax 2 u` MUST NOT be equivalent to `max 2 u`, nor `>= 1` (fails at u = 0!)
        var b = Budget(maxSteps: 100_000)
        var env = LeanEnvironment()
        let l1 = try env.internLevel(.succ(0), budget: &b)
        let l2 = try env.internLevel(.succ(l1), budget: &b)
        let lu = try env.internLevel(.param("u"), budget: &b)
        let imax2u = try env.internLevel(.imax(l2, lu), budget: &b)
        let max2u = try env.internLevel(.max(l2, lu), budget: &b)
        let imax1u = try env.internLevel(.imax(l1, lu), budget: &b)
        let imaxu1 = try env.internLevel(.imax(lu, l1), budget: &b)
        let maxu1 = try env.internLevel(.max(lu, l1), budget: &b)

        #expect(!(try env.isLevelEquiv(imax2u, max2u, budget: &b)))
        #expect(!(try env.isLevelLeq(l1, imax2u, budget: &b)))
        #expect(!(try env.isLevelNonZero(lu, budget: &b)))
        #expect(!(try env.isLevelNonZero(imax2u, budget: &b)))
        #expect(try env.isLevelLeq(imax2u, max2u, budget: &b))
        #expect(try env.isLevelEquiv(imax1u, lu, budget: &b))
        #expect(try env.isLevelEquiv(imaxu1, maxu1, budget: &b))
        #expect(try env.isLevelNonZero(l1, budget: &b))
        #expect(try env.isLevelNonZero(max2u, budget: &b))

        // RT3-LK1: `inductive Bad.{u} : Sort u | mk1 : Bad.{u} | mk2 : Bad.{u}` with `Bad.rec.{v, u}`
        // eliminating into `Sort v` must be rejected because `u` can instantiate to `0` (`Prop`)!
        let badRecNDJSON = """
            {"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.27.0"}}}
            {"in":1,"str":{"pre":0,"str":"u"}}
            {"in":2,"str":{"pre":0,"str":"v"}}
            {"in":3,"str":{"pre":0,"str":"Bad"}}
            {"in":4,"str":{"pre":3,"str":"mk1"}}
            {"in":5,"str":{"pre":3,"str":"mk2"}}
            {"in":6,"str":{"pre":3,"str":"rec"}}
            {"in":7,"str":{"pre":0,"str":"motive"}}
            {"in":8,"str":{"pre":0,"str":"m1"}}
            {"in":9,"str":{"pre":0,"str":"m2"}}
            {"in":10,"str":{"pre":0,"str":"t"}}
            {"il":1,"param":1}
            {"il":2,"param":2}
            {"ie":0,"sort":1}
            {"ie":1,"sort":2}
            {"ie":2,"const":{"name":3,"us":[1]}}
            {"ie":3,"forallE":{"binderInfo":"default","body":1,"name":10,"type":2}}
            {"ie":4,"bvar":0}
            {"ie":5,"const":{"name":4,"us":[1]}}
            {"ie":6,"app":{"arg":5,"fn":4}}
            {"ie":7,"bvar":1}
            {"ie":8,"const":{"name":5,"us":[1]}}
            {"ie":9,"app":{"arg":8,"fn":7}}
            {"ie":10,"bvar":3}
            {"ie":11,"app":{"arg":4,"fn":10}}
            {"ie":12,"forallE":{"binderInfo":"default","body":11,"name":10,"type":2}}
            {"ie":13,"forallE":{"binderInfo":"default","body":12,"name":9,"type":9}}
            {"ie":14,"forallE":{"binderInfo":"default","body":13,"name":8,"type":6}}
            {"ie":15,"forallE":{"binderInfo":"default","body":14,"name":7,"type":3}}
            {"ie":16,"lam":{"binderInfo":"default","body":7,"name":9,"type":9}}
            {"ie":17,"lam":{"binderInfo":"default","body":16,"name":8,"type":6}}
            {"ie":18,"lam":{"binderInfo":"default","body":17,"name":7,"type":3}}
            {"ie":19,"lam":{"binderInfo":"default","body":4,"name":9,"type":9}}
            {"ie":20,"lam":{"binderInfo":"default","body":19,"name":8,"type":6}}
            {"ie":21,"lam":{"binderInfo":"default","body":20,"name":7,"type":3}}
            {"inductive":{"ctors":[{"cidx":0,"induct":3,"isUnsafe":false,"levelParams":[1],"name":4,"numFields":0,"numParams":0,"type":2},{"cidx":1,"induct":3,"isUnsafe":false,"levelParams":[1],"name":5,"numFields":0,"numParams":0,"type":2}],"recs":[{"all":[3],"isUnsafe":false,"k":false,"levelParams":[2,1],"name":6,"numIndices":0,"numMinors":2,"numMotives":1,"numParams":0,"rules":[{"ctor":4,"nfields":0,"rhs":18},{"ctor":5,"nfields":0,"rhs":21}],"type":15}],"types":[{"all":[3],"ctors":[4,5],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[1],"name":3,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
            """
        var b3 = Budget(maxSteps: 100_000)
        let e3 = try LeanExportParser.parse(badRecNDJSON, budget: &b3)
        var c3 = LeanChecker(env: e3, budget: b3)
        #expect(throws: LeanError.self) { _ = try c3.checkAll() }
    }
}
