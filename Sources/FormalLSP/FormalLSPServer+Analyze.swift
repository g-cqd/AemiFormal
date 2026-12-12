internal import FormalSAT
internal import FormalSupport
internal import Foundation
internal import PlusCal
internal import TLACore
internal import TLAPS

extension FormalLSPServer {
    static func analyze(uri: String, text: String) -> DocumentAnalysis {
        if uri.hasSuffix(".smt2") {
            return analyzeSMT2(uri: uri, text: text)
        }
        return analyzeTLA(uri: uri, text: text)
    }

    private static func analyzeSMT2(uri: String, text: String) -> DocumentAnalysis {
        var budget = Budget(maxSteps: 1_000_000)
        var diagnostics: [LSPDiagnostic] = []
        var symbols: [LSPDocumentSymbol] = []
        var hoverTable: [String: String] = [:]

        do {
            let script = try SMTLibParser.parse(text, budget: &budget)
            for cmd in script.commands {
                switch cmd {
                    case .declareConst(let name, let sort):
                        let range = findSymbolRange(name: name, in: text)
                        symbols.append(
                            LSPDocumentSymbol(
                                name: name,
                                detail: "\(sort)",
                                kind: 14,
                                range: range,
                                selectionRange: range
                            )
                        )
                        hoverTable[name] = "```smt2\n(declare-const \(name) \(sort))\n```"
                    case .declareFun(let name, let argSorts, let retSort):
                        let range = findSymbolRange(name: name, in: text)
                        let sig = "(\(argSorts.map { "\($0)" }.joined(separator: " "))) -> \(retSort)"
                        symbols.append(
                            LSPDocumentSymbol(name: name, detail: sig, kind: 12, range: range, selectionRange: range)
                        )
                        hoverTable[name] = "```smt2\n(declare-fun \(name) \(sig))\n```"
                    default:
                        break
                }
            }
            let verdicts = try SMTSolver.runWithOutput(script: script, budget: &budget).results
            for (idx, v) in verdicts.enumerated() where v == .sat {
                diagnostics.append(
                    LSPDiagnostic(
                        range: zeroRange,
                        severity: 2,
                        source: "aemiformal.smt",
                        message: "check-sat #\(idx + 1) is satisfiable (counterexample exists)"
                    )
                )
            }
        } catch {
            diagnostics.append(
                LSPDiagnostic(range: zeroRange, severity: 1, source: "aemiformal.smt", message: "\(error)")
            )
        }
        return DocumentAnalysis(uri: uri, diagnostics: diagnostics, symbols: symbols, hoverTable: hoverTable)
    }

    private static func analyzeTLA(uri: String, text: String) -> DocumentAnalysis {
        var budget = Budget(maxSteps: 1_000_000)
        var diagnostics: [LSPDiagnostic] = []
        var symbols: [LSPDocumentSymbol] = []
        var hoverTable: [String: String] = [:]

        var effectiveSource = text
        if text.contains("--algorithm") || text.contains("--fair algorithm") {
            do {
                effectiveSource = try PlusCalTranslator.translateToTLA(text, budget: &budget)
            } catch {
                diagnostics.append(
                    LSPDiagnostic(range: zeroRange, severity: 1, source: "aemiformal.pluscal", message: "\(error)")
                )
            }
        }

        do {
            let doc = try TLAPSParser.parse(effectiveSource, budget: &budget)
            let module = try TLAParser.parse(doc.baseModuleSource, budget: &budget)
            let modRange = findSymbolRange(name: module.name, in: text)
            symbols.append(
                LSPDocumentSymbol(
                    name: module.name,
                    detail: "TLA+ MODULE",
                    kind: 2,
                    range: modRange,
                    selectionRange: modRange
                )
            )
            hoverTable[module.name] = "**TLA+ Module** `\(module.name)`"

            for v in module.variables {
                let r = findSymbolRange(name: v, in: text)
                symbols.append(LSPDocumentSymbol(name: v, detail: "VARIABLE", kind: 13, range: r, selectionRange: r))
                hoverTable[v] = "**TLA+ Variable** `\(v)`"
            }
            for c in module.constants {
                let r = findSymbolRange(name: c, in: text)
                symbols.append(LSPDocumentSymbol(name: c, detail: "CONSTANT", kind: 14, range: r, selectionRange: r))
                hoverTable[c] = "**TLA+ Constant** `\(c)`"
            }
            for defName in module.definitions.keys.sorted() {
                guard let def = module.definitions[defName] else { continue }
                let r = findSymbolRange(name: defName, in: text)
                let sig = def.parameters.isEmpty ? defName : "\(defName)(\(def.parameters.joined(separator: ", ")))"
                symbols.append(LSPDocumentSymbol(name: defName, detail: sig, kind: 12, range: r, selectionRange: r))
                hoverTable[defName] = "**TLA+ Operator** `\(sig)`"
            }
            for thm in doc.theorems {
                let r = findSymbolRange(name: thm.name, in: text)
                symbols.append(
                    LSPDocumentSymbol(name: thm.name, detail: "THEOREM", kind: 12, range: r, selectionRange: r)
                )
                hoverTable[thm.name] = "**TLAPS Theorem** `\(thm.name)`"
            }
            if !doc.theorems.isEmpty {
                try appendTLAPSDiagnostics(
                    source: effectiveSource,
                    originalText: text,
                    into: &diagnostics,
                    budget: &budget
                )
            }
        } catch {
            diagnostics.append(
                LSPDiagnostic(range: zeroRange, severity: 1, source: "aemiformal.tla", message: "\(error)")
            )
        }
        return DocumentAnalysis(uri: uri, diagnostics: diagnostics, symbols: symbols, hoverTable: hoverTable)
    }

    private static func appendTLAPSDiagnostics(
        source: String,
        originalText: String,
        into diagnostics: inout [LSPDiagnostic],
        budget: inout Budget
    ) throws {
        let report = try TLAPSChecker.check(source: source, bitWidth: 16, budget: &budget)
        for entry in report.entries {
            switch entry.status {
                case .proved: break
                case .omitted:
                    diagnostics.append(
                        LSPDiagnostic(
                            range: findSymbolRange(name: entry.obligation.theoremName, in: originalText),
                            severity: 2,
                            source: "aemiformal.tlaps",
                            message: "Proof step \(entry.obligation.stepRef) is OMITTED"
                        )
                    )
                case .failed(let cex):
                    diagnostics.append(
                        LSPDiagnostic(
                            range: findSymbolRange(name: entry.obligation.theoremName, in: originalText),
                            severity: 1,
                            source: "aemiformal.tlaps",
                            message: "Proof step \(entry.obligation.stepRef) failed: \(cex)"
                        )
                    )
            }
        }
    }

    static func identifierAt(position: LSPPosition, in text: String) -> String? {
        let lines = text.split(separator: "\n", omittingEmptySubsequences: false).map(String.init)
        guard position.line >= 0 && position.line < lines.count else { return nil }
        let chars = Array(lines[position.line])
        guard position.character >= 0 && position.character < chars.count else { return nil }
        guard isIdentChar(chars[position.character]) else { return nil }
        var start = position.character
        while start > 0 && isIdentChar(chars[start - 1]) { start -= 1 }
        var end = position.character
        while end + 1 < chars.count && isIdentChar(chars[end + 1]) { end += 1 }
        return String(chars[start ... end])
    }

    private static func isIdentChar(_ ch: Character) -> Bool {
        ch.isLetter || ch.isNumber || ch == "_" || ch == "-" || ch == "."
    }

    private static let zeroRange = LSPRange(
        start: LSPPosition(line: 0, character: 0),
        end: LSPPosition(line: 0, character: 1)
    )

    private static func findSymbolRange(name: String, in text: String) -> LSPRange {
        let lines = text.split(separator: "\n", omittingEmptySubsequences: false)
        for (lineIdx, raw) in lines.enumerated() {
            let line = String(raw)
            if let range = line.range(of: name) {
                let col = line.distance(from: line.startIndex, to: range.lowerBound)
                return LSPRange(
                    start: LSPPosition(line: lineIdx, character: col),
                    end: LSPPosition(line: lineIdx, character: col + name.count)
                )
            }
        }
        return zeroRange
    }
}
