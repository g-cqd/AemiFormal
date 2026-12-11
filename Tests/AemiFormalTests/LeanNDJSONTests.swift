import FormalSupport
import LeanKernel
import Testing

@Suite("LeanKernel NDJSON v3.0/v3.1 (AemiJSONEngine)")
struct LeanNDJSONTests {
    @Test("parses and type-checks v3.1 NDJSON inductive, recursor, proj, def, and thm")
    func checksNDJSONInductiveAndRecursor() throws {
        let ndjson = """
            {"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.27.0"}}}
            {"in":1,"str":{"pre":0,"str":"Nat"}}
            {"il":1,"succ":0}
            {"ie":0,"sort":1}
            {"in":2,"str":{"pre":1,"str":"zero"}}
            {"in":3,"str":{"pre":1,"str":"succ"}}
            {"ie":1,"const":{"name":1,"us":[]}}
            {"in":4,"str":{"pre":0,"str":"n"}}
            {"ie":2,"forallE":{"binderInfo":"default","body":1,"name":4,"type":1}}
            {"in":5,"str":{"pre":1,"str":"rec"}}
            {"in":6,"str":{"pre":0,"str":"u"}}
            {"il":2,"param":6}
            {"in":7,"str":{"pre":0,"str":"motive"}}
            {"in":8,"str":{"pre":0,"str":"t"}}
            {"ie":3,"sort":2}
            {"ie":4,"forallE":{"binderInfo":"default","body":3,"name":8,"type":1}}
            {"in":9,"str":{"pre":0,"str":"zero"}}
            {"ie":5,"bvar":0}
            {"ie":6,"const":{"name":2,"us":[]}}
            {"ie":7,"app":{"arg":6,"fn":5}}
            {"in":10,"str":{"pre":0,"str":"succ"}}
            {"in":11,"str":{"pre":0,"str":"n_ih"}}
            {"ie":8,"bvar":2}
            {"ie":9,"app":{"arg":5,"fn":8}}
            {"ie":10,"bvar":3}
            {"ie":11,"const":{"name":3,"us":[]}}
            {"ie":12,"bvar":1}
            {"ie":13,"app":{"arg":12,"fn":11}}
            {"ie":14,"app":{"arg":13,"fn":10}}
            {"ie":15,"forallE":{"binderInfo":"default","body":14,"name":11,"type":9}}
            {"ie":16,"forallE":{"binderInfo":"default","body":15,"name":4,"type":1}}
            {"ie":17,"app":{"arg":5,"fn":10}}
            {"ie":18,"forallE":{"binderInfo":"default","body":17,"name":8,"type":1}}
            {"ie":19,"forallE":{"binderInfo":"default","body":18,"name":10,"type":16}}
            {"ie":20,"forallE":{"binderInfo":"default","body":19,"name":9,"type":7}}
            {"ie":21,"forallE":{"binderInfo":"implicit","body":20,"name":7,"type":4}}
            {"ie":22,"lam":{"binderInfo":"default","body":12,"name":10,"type":16}}
            {"ie":23,"lam":{"binderInfo":"default","body":22,"name":9,"type":7}}
            {"ie":24,"lam":{"binderInfo":"default","body":23,"name":7,"type":4}}
            {"ie":25,"app":{"arg":5,"fn":12}}
            {"ie":26,"const":{"name":5,"us":[2]}}
            {"ie":27,"app":{"arg":10,"fn":26}}
            {"ie":28,"app":{"arg":8,"fn":27}}
            {"ie":29,"app":{"arg":12,"fn":28}}
            {"ie":30,"app":{"arg":5,"fn":29}}
            {"ie":31,"app":{"arg":30,"fn":25}}
            {"ie":32,"lam":{"binderInfo":"default","body":31,"name":4,"type":1}}
            {"ie":33,"lam":{"binderInfo":"default","body":32,"name":10,"type":16}}
            {"ie":34,"lam":{"binderInfo":"default","body":33,"name":9,"type":7}}
            {"ie":35,"lam":{"binderInfo":"default","body":34,"name":7,"type":4}}
            {"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":0,"numParams":0,"type":1},{"cidx":1,"induct":1,"isUnsafe":false,"levelParams":[],"name":3,"numFields":1,"numParams":0,"type":2}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[6],"name":5,"numIndices":0,"numMinors":2,"numMotives":1,"numParams":0,"rules":[{"ctor":2,"nfields":0,"rhs":24},{"ctor":3,"nfields":1,"rhs":35}],"type":21}],"types":[{"all":[1],"ctors":[2,3],"isRec":true,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
            {"in":12,"str":{"pre":0,"str":"idNat"}}
            {"ie":36,"lam":{"binderInfo":"default","body":5,"name":4,"type":1}}
            {"ie":37,"mdata":{"data":{},"expr":36}}
            {"def":{"all":[12],"hints":{"regular":1},"levelParams":[],"name":12,"safety":"safe","type":2,"value":37}}
            {"in":13,"str":{"pre":0,"str":"secretZero"}}
            {"ie":38,"natVal":"0"}
            {"opaque":{"all":[13],"isUnsafe":false,"levelParams":[],"name":13,"type":1,"value":38}}
            """
        var budget = Budget(maxSteps: 100_000)
        let env = try LeanExportParser.parse(ndjson, budget: &budget)
        var checker = LeanChecker(env: env, budget: budget)
        let report = try checker.checkAll()
        #expect(report.checkedDeclarations == 6)

        // Opaque constant must NOT unfold during WHNF.
        let secretRef = try checker.env.internExpr(.const(name: "secretZero", levels: []), budget: &checker.budget)
        let zeroRef = try checker.env.internExpr(.const(name: "Nat.zero", levels: []), budget: &checker.budget)
        #expect(try !checker.isDefEq(secretRef, zeroRef))
    }

    @Test("rejects unsound projection of non-Prop field out of Prop structure (ProjFromProp)")
    func rejectsProjFromPropExploit() throws {
        let ndjson = """
            {"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.27.0"}}}
            {"in":1,"str":{"pre":0,"str":"Wrap"}}
            {"in":2,"str":{"pre":1,"str":"mk"}}
            {"in":3,"str":{"pre":1,"str":"rec"}}
            {"in":4,"str":{"pre":0,"str":"unwrap"}}
            {"ie":0,"sort":0}
            {"ie":1,"const":{"name":1,"us":[]}}
            {"ie":2,"forallE":{"binderInfo":"default","body":1,"name":4,"type":0}}
            {"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":1,"numParams":0,"type":2}],"recs":[],"types":[{"all":[1],"ctors":[2],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
            {"in":5,"str":{"pre":0,"str":"w"}}
            {"in":6,"str":{"pre":0,"str":"bad"}}
            {"ie":3,"bvar":0}
            {"ie":4,"proj":{"idx":0,"struct":3,"typeName":1}}
            {"ie":5,"forallE":{"binderInfo":"default","body":0,"name":5,"type":1}}
            {"ie":6,"lam":{"binderInfo":"default","body":4,"name":5,"type":1}}
            {"def":{"all":[6],"hints":"opaque","levelParams":[],"name":6,"safety":"safe","type":5,"value":6}}
            """
        var budget = Budget(maxSteps: 100_000)
        let env = try LeanExportParser.parse(ndjson, budget: &budget)
        var checker = LeanChecker(env: env, budget: budget)
        #expect(throws: LeanError.self) {
            _ = try checker.checkAll()
        }
    }

    @Test("reports exact line number on malformed NDJSON")
    func reportsMalformedNDJSONLine() {
        let ndjson = """
            {"meta":{"format":{"version":"3.1.0"}}}
            {"in":1,"str":{"pre":0,"str":"A"}}
            {"broken": [}
            """
        var budget = Budget(maxSteps: 10_000)
        do {
            _ = try LeanExportParser.parse(ndjson, budget: &budget)
            Issue.record("expected parseError")
        } catch let err {
            if case .parseError(let line, _) = err {
                #expect(line == 3)
            } else {
                Issue.record("unexpected error: \(err)")
            }
        }
    }

    @Test("rejects two comma-separated JSON objects on a single NDJSON line")
    func rejectsMultipleObjectsOnOneLine() {
        let ndjson = """
            {"meta":{"format":{"version":"3.1.0"}}}
            {"in":1,"str":{"pre":0,"str":"A"}}, {"in":2,"str":{"pre":0,"str":"B"}}
            """
        var budget = Budget(maxSteps: 10_000)
        do {
            _ = try LeanExportParser.parse(ndjson, budget: &budget)
            Issue.record("expected parseError on line 2")
        } catch let err {
            if case .parseError(let line, _) = err {
                #expect(line == 2)
            } else {
                Issue.record("unexpected error: \(err)")
            }
        }
    }
}
