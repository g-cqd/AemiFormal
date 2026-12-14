import FormalSupport
import Testing

@testable import FormalSAT

@Suite("O2 Oracle: Random 3-SAT CNF CDCL + RUP Self-Check")
struct CDCLAndRUPOracleTests {
    @Test("O2: 500 random 3-SAT CNFs verify model satisfaction on SAT and RUP proof acceptance on UNSAT")
    func o2Random3SATCDCLAndRUP() throws {
        var rng: UInt64 = 0x9E37_79B9_7F4A_7C15
        func nextRand() -> UInt64 {
            rng ^= rng >> 12
            rng ^= rng << 25
            rng ^= rng >> 27
            return rng &* 2_685_821_657_736_338_717
        }

        var satCount = 0
        var unsatCount = 0
        for seed in 0 ..< 500 {
            let nVars = 4 + Int(nextRand() % 8)
            let ratio = 25 + Int(nextRand() % 45)
            let nClauses = max(1, (nVars * ratio) / 10)
            var clauses: [[SATLiteral]] = []
            clauses.reserveCapacity(nClauses)
            for _ in 0 ..< nClauses {
                var cl: [SATLiteral] = []
                for _ in 0 ..< 3 {
                    let v = Int(nextRand() % UInt64(nVars))
                    let neg = (nextRand() & 1) == 1
                    cl.append(SATLiteral(variable: v, isNegated: neg))
                }
                clauses.append(cl)
            }

            var solver = CDCLSolver(recordProof: true)
            for _ in 0 ..< nVars { _ = solver.newVariable() }
            for cl in clauses { solver.addClause(cl) }
            var budget = Budget(maxSteps: 1_000_000)
            let result = try solver.solve(budget: &budget)
            switch result {
                case .sat(let model):
                    satCount += 1
                    for cl in clauses {
                        let satisfied = cl.contains { lit in
                            let val = model[lit.variable]
                            return lit.isNegated ? !val : val
                        }
                        #expect(satisfied, "Seed \(seed): SAT model violates clause \(cl)")
                    }
                case .unsat:
                    unsatCount += 1
                    #expect(
                        RUPChecker.verify(originalClauses: clauses, proof: solver.rupProof),
                        "Seed \(seed): RUPChecker rejected CDCL UNSAT proof"
                    )
            }
        }
        #expect(satCount > 50 && unsatCount > 50)
    }
}
