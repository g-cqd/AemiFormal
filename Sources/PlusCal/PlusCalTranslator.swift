public import FormalSupport
public import TLACore

/// Iterative translator compiling PlusCal algorithms into idiomatic TLA+ source and ``TLAModule``
/// ASTs directly checkable by ``TLC`` and ``Symbolic`` (Roadmap 0018, ADR-0003).
public enum PlusCalTranslator {
    struct LabelBlock {
        let name: String
        let processName: String?
        let stmts: [Int]
        let fallthroughLabel: String
    }

    struct LoweringState {
        let program: PlusCalProgram
        let isMultiProcess: Bool
        let allVarNames: [String]
        let localVarOwners: [String: String]
        var nextAutoLabel = 1
        var blocks: [LabelBlock] = []

        mutating func freshLabel(prefix: String = "Lbl") -> String {
            let name = "\(prefix)_\(nextAutoLabel)"
            nextAutoLabel += 1
            return name
        }
    }

    private struct Pending {
        let label: String
        let stmts: [Int]
        let next: String
    }

    /// Translates PlusCal source (standalone or embedded inside a TLA+ module comment) into TLA+.
    public static func translateToTLA(_ source: String, budget: inout Budget) throws(PlusCalError) -> String {
        let program = try PlusCalParser.parse(source, budget: &budget)
        return try translate(program: program, budget: &budget)
    }

    /// Translates PlusCal source and parses the generated TLA+ into a ``TLAModule``.
    public static func translateToModule(_ source: String, budget: inout Budget) throws(PlusCalError) -> TLAModule {
        let tla = try translateToTLA(source, budget: &budget)
        do {
            return try TLAParser.parse(tla, budget: &budget)
        } catch {
            throw .tlaParseFailed(error)
        }
    }

    /// Translates a parsed ``PlusCalProgram`` into TLA+ source text.
    public static func translate(program: PlusCalProgram, budget: inout Budget) throws(PlusCalError) -> String {
        let isMulti = !program.processes.isEmpty
        var allVars = program.globals.map(\.name)
        var localOwners: [String: String] = [:]
        for proc in program.processes {
            for loc in proc.locals {
                allVars.append(loc.name)
                localOwners[loc.name] = proc.name
            }
        }
        allVars.append("pc")

        var state = LoweringState(
            program: program,
            isMultiProcess: isMulti,
            allVarNames: allVars,
            localVarOwners: localOwners
        )

        var startLabels: [String: String] = [:]
        if isMulti {
            for proc in program.processes {
                startLabels[proc.name] = try lowerBody(
                    proc.body,
                    processName: proc.name,
                    nextLabel: "Done",
                    state: &state,
                    budget: &budget
                )
            }
        } else {
            startLabels["_single"] = try lowerBody(
                program.singleBody,
                processName: nil,
                nextLabel: "Done",
                state: &state,
                budget: &budget
            )
        }

        let generated = try emitModuleBody(state: state, startLabels: startLabels, budget: &budget)
        return assembleOutput(program: program, generated: generated)
    }

    private static func lowerBody(
        _ body: [Int],
        processName: String?,
        nextLabel: String,
        state: inout LoweringState,
        budget: inout Budget
    ) throws(PlusCalError) -> String {
        let (entryLabel, initialItems) = enqueueSequence(
            body,
            processName: processName,
            nextLabel: nextLabel,
            state: &state
        )
        var worklist = initialItems

        while !worklist.isEmpty {
            do { try budget.consumeSteps(operation: "pluscal.lower") } catch { throw .limitExceeded(error) }
            let item = worklist.removeFirst()
            var flat: [Int] = []
            var nextTarget = item.next

            for (idx, stmtID) in item.stmts.enumerated() {
                let stmt = state.program.stmts[stmtID]
                if case .whileLoop(let cond, let loopBody) = stmt {
                    let afterLabel: String
                    if idx + 1 < item.stmts.count {
                        let tail = Array(item.stmts[(idx + 1)...])
                        let (tailEntry, tailItems) = enqueueSequence(
                            tail,
                            processName: processName,
                            nextLabel: item.next,
                            state: &state
                        )
                        afterLabel = tailEntry
                        worklist.append(contentsOf: tailItems)
                    } else {
                        afterLabel = item.next
                    }
                    if !flat.isEmpty {
                        let loopHead = state.freshLabel(prefix: processName ?? "Lbl")
                        nextTarget = loopHead
                        worklist.append(Pending(label: loopHead, stmts: [stmtID], next: afterLabel))
                    } else {
                        let (bodyEntry, bodyItems) = enqueueSequence(
                            loopBody,
                            processName: processName,
                            nextLabel: item.label,
                            state: &state
                        )
                        worklist.append(contentsOf: bodyItems)
                        flat.append(stmtID)
                        nextTarget = "\(bodyEntry)|\(afterLabel)|\(cond)"
                    }
                    break
                }
                flat.append(stmtID)
            }
            state.blocks.append(
                LabelBlock(name: item.label, processName: processName, stmts: flat, fallthroughLabel: nextTarget)
            )
        }
        return entryLabel
    }

    private static func enqueueSequence(
        _ seq: [Int],
        processName: String?,
        nextLabel: String,
        state: inout LoweringState
    ) -> (entry: String, items: [Pending]) {
        let firstLabel: String
        let hasLeadingLabel: Bool
        if let first = seq.first, case .label(let lbl, _) = state.program.stmts[first] {
            firstLabel = lbl
            hasLeadingLabel = true
        } else {
            firstLabel = state.freshLabel(prefix: processName ?? "Lbl")
            hasLeadingLabel = false
        }

        var chunks: [(label: String, stmts: [Int])] = []
        var curLabel = firstLabel
        var curStmts: [Int] = []
        for (i, id) in seq.enumerated() {
            if case .label(let lbl, let inner) = state.program.stmts[id] {
                if i == 0 && hasLeadingLabel {
                    curLabel = lbl
                    curStmts.append(contentsOf: inner)
                } else {
                    if !curStmts.isEmpty || !chunks.isEmpty {
                        chunks.append((curLabel, curStmts))
                    }
                    curLabel = lbl
                    curStmts = inner
                }
            } else {
                curStmts.append(id)
            }
        }
        chunks.append((curLabel, curStmts))

        var out: [Pending] = []
        for idx in 0 ..< chunks.count {
            let nextLbl = idx + 1 < chunks.count ? chunks[idx + 1].label : nextLabel
            out.append(Pending(label: chunks[idx].label, stmts: chunks[idx].stmts, next: nextLbl))
        }
        return (firstLabel, out)
    }

    private static func assembleOutput(program: PlusCalProgram, generated: String) -> String {
        if program.outerModuleName != nil, !program.outerPrefix.isEmpty {
            return program.outerPrefix + "\n" + generated + "\n" + program.outerSuffix
        }
        return """
            ---- MODULE \(program.name) ----
            EXTENDS Integers, Sequences, FiniteSets, TLC
            \(generated)
            ====
            """
    }
}
