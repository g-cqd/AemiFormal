import FormalSupport
import LeanKernel
import Testing

@Suite("LeanKernel Nat/Quot/K-rule & Parallel Checking")
struct LeanExtensionsTests {
    @Test("BigNat handles 2^64 (UInt64.size) and arbitrary-precision arithmetic")
    func bigNatArithmetic() {
        let two64 = BigNat(decimalString: "18446744073709551616")
        #expect(two64 != nil)
        #expect(two64?.decimalDescription == "18446744073709551616")
        #expect(two64?.pred() == BigNat(UInt64.max))
        #expect(BigNat(UInt64.max).succ() == two64)

        let sum = two64!.add(BigNat(42))
        #expect(sum.decimalDescription == "18446744073709551658")
        #expect(sum.sub(two64!) == BigNat(42))
        #expect(BigNat(3).sub(BigNat(10)) == .zero)

        let prod = two64!.mul(two64!)
        #expect(prod.decimalDescription == "340282366920938463463374607431768211456")
        let (q, r) = prod.add(BigNat(7)).divMod(two64!)
        #expect(q == two64)
        #expect(r == BigNat(7))
    }

    @Test("kernel Nat reduction evaluates 2^64 + 5 and matches Nat.zero/Nat.succ")
    func kernelNatReduction() throws {
        var budget = Budget(maxSteps: 50_000)
        var env = LeanEnvironment()
        let type0 = try env.internExpr(.sort(level: try env.internLevel(.succ(0), budget: &budget)), budget: &budget)
        try env.add(
            .inductive(
                .init(
                    name: "Nat",
                    levelParams: [],
                    type: type0,
                    numParams: 0,
                    numIndices: 0,
                    constructors: ["Nat.zero", "Nat.succ"]
                )
            )
        )
        let nat = try env.internExpr(.const(name: "Nat", levels: []), budget: &budget)
        let natToNat = try env.internExpr(.forallE(name: "n", domain: nat, body: nat, info: .default), budget: &budget)
        let natBin = try env.internExpr(
            .forallE(name: "m", domain: nat, body: natToNat, info: .default),
            budget: &budget
        )
        try env.add(
            .constructor(
                .init(
                    name: "Nat.zero",
                    inductiveName: "Nat",
                    levelParams: [],
                    type: nat,
                    numParams: 0,
                    numFields: 0,
                    ctorIndex: 0
                )
            )
        )
        try env.add(
            .constructor(
                .init(
                    name: "Nat.succ",
                    inductiveName: "Nat",
                    levelParams: [],
                    type: natToNat,
                    numParams: 0,
                    numFields: 1,
                    ctorIndex: 1
                )
            )
        )
        try env.add(.axiom(name: "Nat.add", levelParams: [], type: natBin))

        let two64 = try env.internExpr(.litNat(BigNat(decimalString: "18446744073709551616")!), budget: &budget)
        let five = try env.internExpr(.litNat(5), budget: &budget)
        let expected = try env.internExpr(.litNat(BigNat(decimalString: "18446744073709551621")!), budget: &budget)
        let addConst = try env.internExpr(.const(name: "Nat.add", levels: []), budget: &budget)
        let add1 = try env.internExpr(.app(fn: addConst, arg: two64), budget: &budget)
        let addExpr = try env.internExpr(.app(fn: add1, arg: five), budget: &budget)

        var checker = LeanChecker(env: env, budget: budget)
        #expect(try checker.isDefEq(addExpr, expected))

        let zeroLit = try checker.env.internExpr(.litNat(0), budget: &checker.budget)
        let zeroConst = try checker.env.internExpr(.const(name: "Nat.zero", levels: []), budget: &checker.budget)
        #expect(try checker.isDefEq(zeroLit, zeroConst))

        let oneLit = try checker.env.internExpr(.litNat(1), budget: &checker.budget)
        let succConst = try checker.env.internExpr(.const(name: "Nat.succ", levels: []), budget: &checker.budget)
        let succZero = try checker.env.internExpr(.app(fn: succConst, arg: zeroConst), budget: &checker.budget)
        #expect(try checker.isDefEq(oneLit, succZero))
    }

    @Test("Quot.lift reduces Quot.mk a to f a")
    func quotientLiftReduction() throws {
        var budget = Budget(maxSteps: 50_000)
        var env = LeanEnvironment()
        let type0 = try env.internExpr(.sort(level: try env.internLevel(.succ(0), budget: &budget)), budget: &budget)
        try env.add(.axiom(name: "A", levelParams: [], type: type0))
        let aType = try env.internExpr(.const(name: "A", levels: []), budget: &budget)
        try env.add(.axiom(name: "r", levelParams: [], type: aType))
        try env.add(.axiom(name: "f", levelParams: [], type: aType))
        try env.add(.axiom(name: "h", levelParams: [], type: aType))
        try env.add(.axiom(name: "x", levelParams: [], type: aType))
        try env.add(.quotient(name: "Quot.mk", levelParams: [], type: aType))
        try env.add(.quotient(name: "Quot.lift", levelParams: [], type: aType))

        let r = try env.internExpr(.const(name: "r", levels: []), budget: &budget)
        let f = try env.internExpr(.const(name: "f", levels: []), budget: &budget)
        let h = try env.internExpr(.const(name: "h", levels: []), budget: &budget)
        let x = try env.internExpr(.const(name: "x", levels: []), budget: &budget)
        let mk = try env.internExpr(.const(name: "Quot.mk", levels: []), budget: &budget)
        let lift = try env.internExpr(.const(name: "Quot.lift", levels: []), budget: &budget)

        var mkApp = try env.internExpr(.app(fn: mk, arg: aType), budget: &budget)
        mkApp = try env.internExpr(.app(fn: mkApp, arg: r), budget: &budget)
        mkApp = try env.internExpr(.app(fn: mkApp, arg: x), budget: &budget)

        var liftApp = lift
        for arg in [aType, r, aType, f, h, mkApp] {
            liftApp = try env.internExpr(.app(fn: liftApp, arg: arg), budget: &budget)
        }
        let fx = try env.internExpr(.app(fn: f, arg: x), budget: &budget)

        var checker = LeanChecker(env: env, budget: budget)
        #expect(try checker.isDefEq(liftApp, fx))
    }

    @Test("parallel checker matches serial checker across multiple workers")
    func parallelMatchesSerial() async throws {
        var lines = [
            "0.1.0",
            "1 #NS 0 u", "2 #NS 0 A", "3 #NS 0 x",
            "1 #UP 1",
            "0 #ES 1", "1 #EV 0", "2 #EV 1",
            "3 #EP #BD 3 1 2", "4 #EP #BD 2 0 3",
            "5 #EL #BD 3 1 1", "6 #EL #BD 2 0 5"
        ]
        for i in 0 ..< 40 {
            let nid = 10 + i
            lines.append("\(nid) #NS 0 id\(i)")
            lines.append("#DEF \(nid) 4 6 1")
        }
        var budget = Budget(maxSteps: 200_000)
        let env = try LeanExportParser.parse(lines.joined(separator: "\n"), budget: &budget)

        var serial = LeanChecker(env: env, budget: budget)
        let serialReport = try serial.checkAll()
        let parallelReport = try await LeanChecker.checkAllParallel(env: env, budget: budget, workers: 4)
        #expect(parallelReport == serialReport)
        #expect(parallelReport.checkedDeclarations == 40)
    }

    @Test("rejects non-strictly-positive inductive (Bad : Type | mk : (Bad -> False) -> Bad)")
    func rejectsNegativeOccurrenceInductive() throws {
        var budget = Budget(maxSteps: 50_000)
        var env = LeanEnvironment()
        let type0 = try env.internExpr(.sort(level: try env.internLevel(.succ(0), budget: &budget)), budget: &budget)
        let prop = try env.internExpr(.sort(level: 0), budget: &budget)
        try env.add(.axiom(name: "False", levelParams: [], type: prop))
        let falseConst = try env.internExpr(.const(name: "False", levels: []), budget: &budget)
        let badConst = try env.internExpr(.const(name: "Bad", levels: []), budget: &budget)
        // (Bad -> False) -> Bad
        let badToFalse = try env.internExpr(
            .forallE(name: "x", domain: badConst, body: falseConst, info: .default),
            budget: &budget
        )
        let mkType = try env.internExpr(
            .forallE(name: "f", domain: badToFalse, body: badConst, info: .default),
            budget: &budget
        )
        try env.add(
            .inductive(
                .init(
                    name: "Bad",
                    levelParams: [],
                    type: type0,
                    numParams: 0,
                    numIndices: 0,
                    constructors: ["Bad.mk"]
                )
            )
        )
        try env.add(
            .constructor(
                .init(
                    name: "Bad.mk",
                    inductiveName: "Bad",
                    levelParams: [],
                    type: mkType,
                    numParams: 0,
                    numFields: 1,
                    ctorIndex: 0
                )
            )
        )

        var checker = LeanChecker(env: env, budget: budget)
        #expect(throws: LeanError.self) {
            _ = try checker.checkAll()
        }
    }

    @Test("verifies 30-level shared DAG (2^30 tree nodes) in O(N) via inferCache and EquivManager")
    func handlesExponentialDAGLinearly() throws {
        var budget = Budget(maxSteps: 50_000)
        var env = LeanEnvironment()
        let type0 = try env.internExpr(.sort(level: try env.internLevel(.succ(0), budget: &budget)), budget: &budget)
        try env.add(.axiom(name: "T", levelParams: [], type: type0))
        let t = try env.internExpr(.const(name: "T", levels: []), budget: &budget)
        let tToT = try env.internExpr(.forallE(name: "_", domain: t, body: t, info: .default), budget: &budget)
        let combineType = try env.internExpr(
            .forallE(name: "_", domain: t, body: tToT, info: .default),
            budget: &budget
        )
        try env.add(.axiom(name: "base", levelParams: [], type: t))
        try env.add(.axiom(name: "combine", levelParams: [], type: combineType))

        let combine = try env.internExpr(.const(name: "combine", levels: []), budget: &budget)
        var cur = try env.internExpr(.const(name: "base", levels: []), budget: &budget)
        for _ in 0 ..< 30 {
            let half = try env.internExpr(.app(fn: combine, arg: cur), budget: &budget)
            cur = try env.internExpr(.app(fn: half, arg: cur), budget: &budget)
        }
        try env.add(.definition(name: "hugeDAG", levelParams: [], type: t, value: cur))

        var checker = LeanChecker(env: env, budget: budget)
        let report = try checker.checkAll(allowedAxioms: ["T", "base", "combine"])
        #expect(report.checkedDeclarations == 4)
    }

    @Test("verifies structure eta (PLift.up (PLift.down b) == b) and imax 1 u == u")
    func structureEtaAndIMaxOneRule() throws {
        var budget = Budget(maxSteps: 100_000)
        var env = LeanEnvironment()
        let u = try env.internLevel(.param("u"), budget: &budget)
        let one = try env.internLevel(.succ(0), budget: &budget)
        let imax1u = try env.internLevel(.imax(one, u), budget: &budget)
        #expect(try env.isLevelEquiv(imax1u, u, budget: &budget))
        let imaxUU = try env.internLevel(.imax(u, u), budget: &budget)
        #expect(try env.isLevelEquiv(imaxUU, u, budget: &budget))

        let type0 = try env.internExpr(.sort(level: one), budget: &budget)
        try env.add(
            .inductive(
                .init(name: "Box", levelParams: [], type: type0, numParams: 0, numIndices: 0, constructors: ["Box.mk"])
            )
        )
        let box = try env.internExpr(.const(name: "Box", levels: []), budget: &budget)
        try env.add(.axiom(name: "Nat", levelParams: [], type: type0))
        let nat = try env.internExpr(.const(name: "Nat", levels: []), budget: &budget)
        let mkType = try env.internExpr(.forallE(name: "v", domain: nat, body: box, info: .default), budget: &budget)
        try env.add(
            .constructor(
                .init(
                    name: "Box.mk",
                    inductiveName: "Box",
                    levelParams: [],
                    type: mkType,
                    numParams: 0,
                    numFields: 1,
                    ctorIndex: 0
                )
            )
        )

        var checker = LeanChecker(env: env, budget: budget)
        let bVar = try checker.env.freshFVar(name: "b", type: box, budget: &checker.budget)
        let proj0 = try checker.env.internExpr(
            .proj(typeName: "Box", index: 0, structExpr: bVar),
            budget: &checker.budget
        )
        let mkConst = try checker.env.internExpr(.const(name: "Box.mk", levels: []), budget: &checker.budget)
        let reconstructed = try checker.env.internExpr(.app(fn: mkConst, arg: proj0), budget: &checker.budget)
        #expect(try checker.isDefEq(reconstructed, bVar))
        #expect(try checker.isDefEq(bVar, reconstructed))
    }

    @Test("collectAxioms memoization verifies a 500-deep definition chain in O(N) steps")
    func deepChainCollectAxiomsLinear() throws {
        var budget = Budget(maxSteps: 50_000)
        var env = LeanEnvironment()
        let type0 = try env.internExpr(.sort(level: try env.internLevel(.succ(0), budget: &budget)), budget: &budget)
        try env.add(.axiom(name: "T", levelParams: [], type: type0))
        let t = try env.internExpr(.const(name: "T", levels: []), budget: &budget)
        try env.add(.axiom(name: "base", levelParams: [], type: t))
        var prev = try env.internExpr(.const(name: "base", levels: []), budget: &budget)
        for i in 0 ..< 500 {
            let name = "c\(i)"
            try env.add(.definition(name: name, levelParams: [], type: t, value: prev))
            prev = try env.internExpr(.const(name: name, levels: []), budget: &budget)
        }
        var checker = LeanChecker(env: env, budget: budget)
        let report = try checker.checkAll(allowedAxioms: ["T", "base"])
        #expect(report.checkedDeclarations == 502)
        #expect(report.axiomsByDeclaration["c499"] == ["T", "base"])
    }

    @Test("string literal equals String.mk (List.cons (Char.ofNat ...) List.nil) (string_extension)")
    func stringLiteralDefinitionalEquality() throws {
        var budget = Budget(maxSteps: 50_000)
        var env = LeanEnvironment()
        let type0 = try env.internExpr(.sort(level: try env.internLevel(.succ(0), budget: &budget)), budget: &budget)
        try env.add(.axiom(name: "Char", levelParams: [], type: type0))
        try env.add(.axiom(name: "Char.ofNat", levelParams: [], type: type0))
        try env.add(.axiom(name: "List.nil", levelParams: ["u"], type: type0))
        try env.add(.axiom(name: "List.cons", levelParams: ["u"], type: type0))
        try env.add(.axiom(name: "String.mk", levelParams: [], type: type0))

        let litHi = try env.internExpr(.litStr("A"), budget: &budget)
        let charT = try env.internExpr(.const(name: "Char", levels: []), budget: &budget)
        let nilC = try env.internExpr(.const(name: "List.nil", levels: [0]), budget: &budget)
        let nilChar = try env.internExpr(.app(fn: nilC, arg: charT), budget: &budget)
        let consC = try env.internExpr(.const(name: "List.cons", levels: [0]), budget: &budget)
        let consChar = try env.internExpr(.app(fn: consC, arg: charT), budget: &budget)
        let ofNat = try env.internExpr(.const(name: "Char.ofNat", levels: []), budget: &budget)
        let code65 = try env.internExpr(.litNat(65), budget: &budget)
        let charA = try env.internExpr(.app(fn: ofNat, arg: code65), budget: &budget)
        let consA = try env.internExpr(.app(fn: consChar, arg: charA), budget: &budget)
        let listA = try env.internExpr(.app(fn: consA, arg: nilChar), budget: &budget)
        let strMk = try env.internExpr(.const(name: "String.mk", levels: []), budget: &budget)
        let constructedA = try env.internExpr(.app(fn: strMk, arg: listA), budget: &budget)

        var checker = LeanChecker(env: env, budget: budget)
        #expect(try checker.isDefEq(litHi, constructedA))
        #expect(try checker.isDefEq(constructedA, litHi))
    }

    @Test("rejects unsound large elimination from multi-constructor Prop inductive (Or-into-Type exploit)")
    func rejectsUnsoundPropLargeElimination() throws {
        var budget = Budget(maxSteps: 50_000)
        var env = LeanEnvironment()
        let prop = try env.internExpr(.sort(level: 0), budget: &budget)
        let type0 = try env.internExpr(.sort(level: try env.internLevel(.succ(0), budget: &budget)), budget: &budget)
        let badOr = try env.internExpr(.const(name: "BadOr", levels: []), budget: &budget)
        try env.add(
            .inductive(
                .init(
                    name: "BadOr",
                    levelParams: [],
                    type: prop,
                    numParams: 0,
                    numIndices: 0,
                    constructors: ["BadOr.inl", "BadOr.inr"]
                )
            )
        )
        try env.add(
            .constructor(
                .init(
                    name: "BadOr.inl",
                    inductiveName: "BadOr",
                    levelParams: [],
                    type: badOr,
                    numParams: 0,
                    numFields: 0,
                    ctorIndex: 0
                )
            )
        )
        try env.add(
            .constructor(
                .init(
                    name: "BadOr.inr",
                    inductiveName: "BadOr",
                    levelParams: [],
                    type: badOr,
                    numParams: 0,
                    numFields: 0,
                    ctorIndex: 1
                )
            )
        )
        // Bogus recursor attempting large elimination into Type 0: (motive : BadOr -> Type 0) -> ...
        let motiveType = try env.internExpr(
            .forallE(name: "t", domain: badOr, body: type0, info: .default),
            budget: &budget
        )
        let recType = try env.internExpr(
            .forallE(name: "motive", domain: motiveType, body: type0, info: .default),
            budget: &budget
        )
        try env.add(
            .recursor(
                .init(
                    name: "BadOr.rec",
                    inductiveName: "BadOr",
                    levelParams: [],
                    type: recType,
                    numParams: 0,
                    numMotives: 1,
                    numMinors: 2,
                    numIndices: 0,
                    rules: ["BadOr.inl": badOr, "BadOr.inr": badOr]
                )
            )
        )

        var checker = LeanChecker(env: env, budget: budget)
        #expect(throws: LeanError.self) {
            _ = try checker.checkAll()
        }
    }

    @Test("BigNat supports pow, gcd, land, lor, xor, shiftLeft, and shiftRight across 2^64 boundary")
    func bigNatBitwiseAndPowGcd() {
        #expect(BigNat(2).pow(BigNat(64)) == BigNat(UInt64.max).succ())
        #expect(BigNat(48).gcd(BigNat(18)) == BigNat(6))
        #expect(BigNat(0b1100).land(BigNat(0b1010)) == BigNat(0b1000))
        #expect(BigNat(0b1100).lor(BigNat(0b1010)) == BigNat(0b1110))
        #expect(BigNat(0b1100).xor(BigNat(0b1010)) == BigNat(0b0110))
        let shifted = BigNat(1).shiftLeft(BigNat(64))
        #expect(shifted == BigNat(UInt64.max).succ())
        #expect(shifted?.shiftRight(BigNat(64)) == BigNat(1))
        #expect(BigNat(2).pow(BigNat(10_000_000)) == nil)  // safety cap
    }

    @Test(
        "structure eta equates compound application `f s` with `Pair.mk (f s).0 (f s).1` (StateT.run_modifyGet pattern)"
    )
    func appSpineStructureEta() throws {
        var budget = Budget(maxSteps: 100_000)
        var env = LeanEnvironment()
        let type0 = try env.internExpr(.sort(level: try env.internLevel(.succ(0), budget: &budget)), budget: &budget)
        try env.add(.axiom(name: "A", levelParams: [], type: type0))
        let aType = try env.internExpr(.const(name: "A", levels: []), budget: &budget)
        try env.add(
            .inductive(
                .init(
                    name: "Pair",
                    levelParams: [],
                    type: type0,
                    numParams: 0,
                    numIndices: 0,
                    constructors: ["Pair.mk"]
                )
            )
        )
        let pairType = try env.internExpr(.const(name: "Pair", levels: []), budget: &budget)
        let aToPair = try env.internExpr(
            .forallE(name: "y", domain: aType, body: pairType, info: .default),
            budget: &budget
        )
        let mkType = try env.internExpr(
            .forallE(name: "x", domain: aType, body: aToPair, info: .default),
            budget: &budget
        )
        try env.add(
            .constructor(
                .init(
                    name: "Pair.mk",
                    inductiveName: "Pair",
                    levelParams: [],
                    type: mkType,
                    numParams: 0,
                    numFields: 2,
                    ctorIndex: 0
                )
            )
        )
        var checker = LeanChecker(env: env, budget: budget)
        let fVar = try checker.env.freshFVar(name: "f", type: aToPair, budget: &checker.budget)
        let sVar = try checker.env.freshFVar(name: "s", type: aType, budget: &checker.budget)
        let fs = try checker.env.internExpr(.app(fn: fVar, arg: sVar), budget: &checker.budget)
        let p0 = try checker.env.internExpr(.proj(typeName: "Pair", index: 0, structExpr: fs), budget: &checker.budget)
        let p1 = try checker.env.internExpr(.proj(typeName: "Pair", index: 1, structExpr: fs), budget: &checker.budget)
        let mk = try checker.env.internExpr(.const(name: "Pair.mk", levels: []), budget: &checker.budget)
        let mk0 = try checker.env.internExpr(.app(fn: mk, arg: p0), budget: &checker.budget)
        let reconstructed = try checker.env.internExpr(.app(fn: mk0, arg: p1), budget: &checker.budget)

        #expect(try checker.isDefEq(fs, reconstructed))
        #expect(try checker.isDefEq(reconstructed, fs))
    }

    @Test("recursor shape check rejects forged recursor whose major premise inhabits the wrong inductive")
    func forgedRecursorMajorPremiseRejected() throws {
        var budget = Budget(maxSteps: 50_000)
        var env = LeanEnvironment()
        let type0 = try env.internExpr(.sort(level: try env.internLevel(.succ(0), budget: &budget)), budget: &budget)
        try env.add(.axiom(name: "Other", levelParams: [], type: type0))
        let other = try env.internExpr(.const(name: "Other", levels: []), budget: &budget)
        try env.add(
            .inductive(
                .init(
                    name: "MyUnit",
                    levelParams: [],
                    type: type0,
                    numParams: 0,
                    numIndices: 0,
                    constructors: ["MyUnit.mk"]
                )
            )
        )
        let myUnit = try env.internExpr(.const(name: "MyUnit", levels: []), budget: &budget)
        try env.add(
            .constructor(
                .init(
                    name: "MyUnit.mk",
                    inductiveName: "MyUnit",
                    levelParams: [],
                    type: myUnit,
                    numParams: 0,
                    numFields: 0,
                    ctorIndex: 0
                )
            )
        )
        // Forged MyUnit.rec whose major premise is `Other` instead of `MyUnit`.
        let motiveType = try env.internExpr(
            .forallE(name: "t", domain: myUnit, body: type0, info: .default),
            budget: &budget
        )
        let bvar0 = try env.internExpr(.bvar(0), budget: &budget)
        let bvar2 = try env.internExpr(.bvar(2), budget: &budget)
        let motiveApp = try env.internExpr(.app(fn: bvar2, arg: bvar0), budget: &budget)
        let majorBinder = try env.internExpr(
            .forallE(name: "t", domain: other, body: motiveApp, info: .default),
            budget: &budget
        )
        let mkConst = try env.internExpr(.const(name: "MyUnit.mk", levels: []), budget: &budget)
        let minorDom = try env.internExpr(.app(fn: bvar0, arg: mkConst), budget: &budget)
        let minorBinder = try env.internExpr(
            .forallE(name: "h", domain: minorDom, body: majorBinder, info: .default),
            budget: &budget
        )
        let recType = try env.internExpr(
            .forallE(name: "motive", domain: motiveType, body: minorBinder, info: .default),
            budget: &budget
        )
        let ruleRHS = try env.internExpr(
            .lam(
                name: "motive",
                domain: motiveType,
                body: try env.internExpr(
                    .lam(name: "h", domain: minorDom, body: bvar0, info: .default),
                    budget: &budget
                ),
                info: .default
            ),
            budget: &budget
        )
        try env.add(
            .recursor(
                .init(
                    name: "MyUnit.rec",
                    inductiveName: "MyUnit",
                    levelParams: [],
                    type: recType,
                    numParams: 0,
                    numMotives: 1,
                    numMinors: 1,
                    numIndices: 0,
                    isK: false,
                    rules: ["MyUnit.mk": ruleRHS]
                )
            )
        )
        var checker = LeanChecker(env: env, budget: budget)
        #expect(throws: LeanError.self) {
            try checker.checkAll()
        }
    }
}
