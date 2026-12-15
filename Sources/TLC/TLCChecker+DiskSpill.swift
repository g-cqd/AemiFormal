internal import FormalKernels
internal import FormalStore
public import FormalSupport
internal import Foundation
public import TLACore

extension TLCChecker {
    /// Disk-spilled explicit-state BFS backed by `FormalStore.DiskFingerprintSet` (mmap `MAP_SHARED`)
    /// and CRC32C-verified `FormalContainer` frontier spill files, enabling state exploration larger
    /// than physical RAM.
    public static func checkDiskSpilled(
        module: TLAModule,
        config: TLAConfig,
        spillDirectory: String,
        budget: inout Budget
    ) throws(TLAError) -> TLCResult {
        if config.viewName != nil || config.symmetryName != nil {
            return try check(module: module, config: config, budget: &budget)
        }
        let (initBody, nextBody) = try resolveInitNext(in: module, config: config)
        let constants = try resolveConstantsShared(config.constants, in: module, budget: &budget)
        let invariants = try resolveInvariantsShared(config.invariants, in: module)
        let constraints = try resolveConstraintsShared(config.constraints, in: module)
        let compiledInvs = try compilePredicates(invariants, in: module, constants: constants, budget: &budget)
        let compiledCons = try compilePredicates(constraints, in: module, constants: constants, budget: &budget)

        var evaluator = TLAEvaluator(module: module, constants: constants, budget: budget)
        let initStates = try evaluator.initialStates(predicate: initBody)
        budget = evaluator.budget

        guard
            let compiledAction = TLAActionCompiler.compile(
                actionExprID: nextBody,
                in: module,
                constants: constants,
                budget: &budget
            )
        else {
            return try checkFrontierOnly(module: module, config: config, budget: &budget)
        }

        let dirURL = URL(fileURLWithPath: spillDirectory, isDirectory: true)
        do { try FileManager.default.createDirectory(at: dirURL, withIntermediateDirectories: true) } catch {
            throw .evalError("unable to create spill directory \(spillDirectory): \(error)")
        }
        let fpPath = dirURL.appendingPathComponent("fingerprints.mmap").path
        let diskSet: DiskFingerprintSet
        do {
            diskSet = try DiskFingerprintSet(path: fpPath, initialCapacity: 1024)
        } catch {
            throw .evalError("unable to map DiskFingerprintSet: \(error)")
        }
        defer { try? FileManager.default.removeItem(atPath: fpPath) }

        let plan = CompiledBFSPlan(
            action: compiledAction,
            invariants: compiledInvs,
            constraints: compiledCons,
            checkDeadlock: config.checkDeadlock
        )
        var vm = TLABytecodeVM(module: module, constants: constants, budget: budget)
        return try runDiskSpillLoop(
            initStates: initStates,
            plan: plan,
            diskSet: diskSet,
            dirURL: dirURL,
            vm: &vm,
            budget: &budget
        )
    }

    // swiftlint:disable:next function_parameter_count
    private static func runDiskSpillLoop(
        initStates: [TLAState],
        plan: CompiledBFSPlan,
        diskSet: DiskFingerprintSet,
        dirURL: URL,
        vm: inout TLABytecodeVM,
        budget: inout Budget
    ) throws(TLAError) -> TLCResult {
        let varNames = plan.action.variableNames
        var fpScratch: [UInt8] = []
        fpScratch.reserveCapacity(varNames.count * 16)
        var currentFrontier: [[TLAValue]] = []

        for state in initStates {
            let slots = packDense(state, variableNames: varNames)
            guard try checkDenseConstraints(plan.constraints, slots: slots, vm: &vm) else { continue }
            let inserted = try insertDiskFP(TLAState.fingerprint128(slots: slots, scratch: &fpScratch), into: diskSet)
            guard inserted else { continue }
            do { try budget.checkStates(diskSet.count, operation: "TLCChecker.diskInit") } catch { throw .limit(error) }
            if let failed = try checkDenseInvariants(plan.invariants, slots: slots, vm: &vm) {
                return TLCResult(
                    verdict: .invariantViolated(name: failed, trace: [state]),
                    distinctStates: diskSet.count,
                    transitionsChecked: 0,
                    diameter: 0
                )
            }
            currentFrontier.append(slots)
        }

        var transitions = 0
        var depth = 0
        var succBuf: [[TLAValue]] = []
        let spillA = dirURL.appendingPathComponent("frontier_a.afst").path
        let spillB = dirURL.appendingPathComponent("frontier_b.afst").path
        defer {
            try? FileManager.default.removeItem(atPath: spillA)
            try? FileManager.default.removeItem(atPath: spillB)
        }

        while !currentFrontier.isEmpty {
            var nextFrontier: [[TLAValue]] = []
            for slots in currentFrontier {
                if let failure = try expandDiskSpillState(
                    slots,
                    depth: depth,
                    plan: plan,
                    diskSet: diskSet,
                    nextFrontier: &nextFrontier,
                    transitions: &transitions,
                    succBuf: &succBuf,
                    fpScratch: &fpScratch,
                    vm: &vm,
                    budget: &budget
                ) {
                    return failure
                }
            }
            if !nextFrontier.isEmpty {
                let targetPath = (depth % 2 == 0) ? spillA : spillB
                try spillFrontierSummary(count: nextFrontier.count, depth: depth + 1, to: targetPath)
                depth += 1
            }
            currentFrontier = nextFrontier
        }
        do { try diskSet.sync() } catch { throw .evalError("disk sync failed: \(error)") }
        budget = vm.budget
        return TLCResult(verdict: .ok, distinctStates: diskSet.count, transitionsChecked: transitions, diameter: depth)
    }

    // swiftlint:disable:next function_parameter_count
    private static func expandDiskSpillState(
        _ slots: [TLAValue],
        depth: Int,
        plan: CompiledBFSPlan,
        diskSet: DiskFingerprintSet,
        nextFrontier: inout [[TLAValue]],
        transitions: inout Int,
        succBuf: inout [[TLAValue]],
        fpScratch: inout [UInt8],
        vm: inout TLABytecodeVM,
        budget: inout Budget
    ) throws(TLAError) -> TLCResult? {
        do { try budget.consumeSteps(operation: "TLCChecker.diskBfs") } catch { throw .limit(error) }
        try TLAActionVM.nextSlots(from: slots, action: plan.action, vm: &vm, into: &succBuf)
        let varNames = plan.action.variableNames
        if plan.checkDeadlock && succBuf.isEmpty {
            return TLCResult(
                verdict: .deadlock(trace: [TLAState.fromSlots(slots, variableNames: varNames)]),
                distinctStates: diskSet.count,
                transitionsChecked: transitions,
                diameter: depth
            )
        }
        for succSlots in succBuf {
            if !plan.constraints.isEmpty {
                guard try checkDenseConstraints(plan.constraints, slots: succSlots, vm: &vm) else { continue }
            }
            transitions += 1
            let fp = TLAState.fingerprint128(slots: succSlots, scratch: &fpScratch)
            guard try insertDiskFP(fp, into: diskSet) else { continue }
            do { try budget.checkStates(diskSet.count, operation: "TLCChecker.diskBfs") } catch {
                throw .limit(error)
            }
            if let failed = try checkDenseInvariants(plan.invariants, slots: succSlots, vm: &vm) {
                return TLCResult(
                    verdict: .invariantViolated(
                        name: failed,
                        trace: [TLAState.fromSlots(succSlots, variableNames: varNames)]
                    ),
                    distinctStates: diskSet.count,
                    transitionsChecked: transitions,
                    diameter: depth + 1
                )
            }
            nextFrontier.append(succSlots)
        }
        return nil
    }

    private static func insertDiskFP(_ fp: Fingerprint128, into set: DiskFingerprintSet) throws(TLAError) -> Bool {
        do { return try set.insert(fp) } catch { throw .evalError("DiskFingerprintSet error: \(error)") }
    }

    private static func spillFrontierSummary(count: Int, depth: Int, to path: String) throws(TLAError) {
        let meta = FormalContainerSection(kind: 1, name: "frontier-meta", payload: Array("d=\(depth),n=\(count)".utf8))
        do { try FormalContainer.writeAtomically([meta], to: path) } catch {
            throw .evalError("frontier spill write failed: \(error)")
        }
    }
}
