import FormalLSP
import FormalPlugin
import FormalSupport
import Foundation
import Testing

@Suite("M8 Ecosystem: FormalPlugin (0027) & FormalLSP (0028)")
struct FormalPluginAndLSPTests {
    @Test("FormalPluginRegistry dispatches all 5 built-in plugins uniformly")
    func standardPluginRegistryDispatchesAllTools() throws {
        let registry = FormalPluginRegistry.standard()
        #expect(
            registry.registeredIDs == [
                "aemiformal.pluscal", "aemiformal.smt", "aemiformal.symbolic", "aemiformal.tlaps", "aemiformal.tlc"
            ]
        )

        var budget = Budget(maxSteps: 2_000_000)

        let smtResp = try registry.execute(
            pluginID: "aemiformal.smt",
            request: FormalPluginRequest(
                artifactKind: .smt2Script,
                source: "(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (distinct x x))(check-sat)"
            ),
            budget: &budget
        )
        #expect(smtResp.status == .ok)
        #expect(smtResp.summary == "unsat")

        let tlaSpec = """
            ---- MODULE PlugCounter ----
            VARIABLES x
            Init == x = 0
            Next == IF x < 3 THEN x' = x + 1 ELSE x' = x
            Inv == x >= 0 /\\ x <= 3
            ====
            """
        let tlcResp = try registry.execute(
            pluginID: "aemiformal.tlc",
            request: FormalPluginRequest(
                artifactKind: .tlaModule,
                source: tlaSpec,
                options: ["invariants": "Inv"]
            ),
            budget: &budget
        )
        #expect(tlcResp.status == .ok)
        #expect(tlcResp.metrics["distinctStates"] == 4)

        let symResp = try registry.execute(
            pluginID: "aemiformal.symbolic",
            request: FormalPluginRequest(
                artifactKind: .tlaModule,
                source: tlaSpec,
                options: ["mode": "ic3", "invariant": "Inv", "bits": "8"]
            ),
            budget: &budget
        )
        #expect(symResp.status == .ok)
        #expect(symResp.summary == "proved")

        let pcalResp = try registry.execute(
            pluginID: "aemiformal.pluscal",
            request: FormalPluginRequest(
                artifactKind: .plusCal,
                source: """
                    ---- MODULE PC ----
                    (* --algorithm PC { variable x = 0; { A: x := 1; } } *)
                    ====
                    """
            ),
            budget: &budget
        )
        #expect(pcalResp.status == .ok)
        #expect(pcalResp.summary.contains("Init =="))

        let tlapsResp = try registry.execute(
            pluginID: "aemiformal.tlaps",
            request: FormalPluginRequest(
                artifactKind: .tlapsProof,
                source: """
                    ---- MODULE P ----
                    VARIABLES x
                    THEOREM T == x = 0 => x >= 0
                    PROOF OBVIOUS
                    ====
                    """,
                options: ["bits": "8"]
            ),
            budget: &budget
        )
        #expect(tlapsResp.status == .ok)
        #expect(tlapsResp.metrics["proved"] == 1)
    }

    @Test(
        "FormalLSPServer handles JSON-RPC initialize, didOpen diagnostics, documentSymbol & hover for TLA+/TLAPS & SMT2"
    )
    func lspServerJSONRPCEndToEnd() throws {
        var server = FormalLSPServer()

        // 1. initialize
        let initReq = Data(#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#.utf8)
        let initOut = server.handleJSONRPC(initReq)
        #expect(initOut.count == 1)
        let initJSON = try #require(JSONSerialization.jsonObject(with: initOut[0]) as? [String: Any])
        let initRes = try #require(initJSON["result"] as? [String: Any])
        #expect(initRes["capabilities"] != nil)

        // 2. Open TLA+ document with one proved theorem and one omitted step
        let tlaText = """
            ---- MODULE DemoLSP ----
            VARIABLES x
            Init == x = 0
            THEOREM Good == x = 0 => x >= 0
            PROOF OBVIOUS
            THEOREM Todo == x = 0 => x = 0
            PROOF OMITTED
            ====
            """
        let openPayload = try JSONSerialization.data(withJSONObject: [
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": ["textDocument": ["uri": "file:///DemoLSP.tla", "languageId": "tlaplus", "text": tlaText]]
        ])
        let diagOut = server.handleJSONRPC(openPayload)
        #expect(diagOut.count == 1)
        let diagJSON = try #require(JSONSerialization.jsonObject(with: diagOut[0]) as? [String: Any])
        let diagParams = try #require(diagJSON["params"] as? [String: Any])
        let diags = try #require(diagParams["diagnostics"] as? [[String: Any]])
        #expect(diags.count == 1)
        #expect((diags[0]["message"] as? String)?.contains("OMITTED") == true)

        // 3. documentSymbol
        let syms = server.documentSymbols(uri: "file:///DemoLSP.tla")
        let names = Set(syms.map(\.name))
        #expect(names.contains("DemoLSP"))
        #expect(names.contains("x"))
        #expect(names.contains("Init"))
        #expect(names.contains("Good"))

        // 4. hover on `Init` (line 2, col 1)
        let hover = server.hover(uri: "file:///DemoLSP.tla", position: LSPPosition(line: 2, character: 1))
        #expect(hover?.markdown.contains("Init") == true)

        // 5. SMT-LIB 2 document analysis
        let smtAnalysis = server.updateDocument(
            uri: "file:///check.smt2",
            text: "(set-logic QF_BV)\n(declare-const a (_ BitVec 8))\n(assert (= a #x00))\n(check-sat)"
        )
        #expect(smtAnalysis.symbols.contains { $0.name == "a" })
        #expect(smtAnalysis.diagnostics.count == 1)  // warning: sat counterexample exists

        // 6. Content-Length framing round-trip (split across partial chunks)
        let framed = FormalLSPTransport.frame(initReq) + FormalLSPTransport.frame(openPayload)
        var rxBuf = Data(framed.prefix(12))
        #expect(FormalLSPTransport.drainMessages(from: &rxBuf).isEmpty)
        rxBuf.append(framed.dropFirst(12))
        let drained = FormalLSPTransport.drainMessages(from: &rxBuf)
        #expect(drained == [initReq, openPayload])
        #expect(rxBuf.isEmpty)
    }
}
