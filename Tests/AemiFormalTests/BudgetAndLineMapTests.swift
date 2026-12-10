import FormalSupport
import Testing

struct BudgetAndLineMapTests {
    @Test func `Budget tracks steps and stops an otherwise unbounded loop`() throws {
        var budget = Budget(maxSteps: 5, maxDepth: 2, maxBytes: 10, maxNodes: 3, maxStates: 2)
        var iterations = 0
        var tripped: LimitError?
        while true {
            do {
                try budget.consumeSteps(operation: "loop")
                iterations += 1
            } catch {
                tripped = error
                break
            }
        }
        #expect(iterations == 5)
        #expect(tripped == LimitError(kind: .steps, limit: 5, operation: "loop"))
        #expect(budget.remainingSteps == 0)
        #expect(throws: LimitError(kind: .depth, limit: 2, operation: "stack")) {
            try budget.checkDepth(3, operation: "stack")
        }
        #expect(throws: LimitError(kind: .bytes, limit: 10, operation: "read")) {
            try budget.checkBytes(11, operation: "read")
        }
        #expect(throws: LimitError(kind: .nodes, limit: 3, operation: "arena")) {
            try budget.checkNodes(4, operation: "arena")
        }
        #expect(throws: LimitError(kind: .states, limit: 2, operation: "bfs")) {
            try budget.checkStates(3, operation: "bfs")
        }
    }

    @Test func `LineMap resolves 1-based line and column offsets and clamps out-of-bounds`() {
        let map = LineMap(text: "abc\nde\nfg")
        #expect(map.lineCount == 3)
        #expect(map.position(of: -5) == LineMap.Position(line: 1, column: 1))
        #expect(map.position(of: 0) == LineMap.Position(line: 1, column: 1))
        #expect(map.position(of: 3) == LineMap.Position(line: 1, column: 4))
        #expect(map.position(of: 4) == LineMap.Position(line: 2, column: 1))
        #expect(map.position(of: 6) == LineMap.Position(line: 2, column: 3))
        #expect(map.position(of: 7) == LineMap.Position(line: 3, column: 1))
        #expect(map.position(of: 99) == LineMap.Position(line: 3, column: 3))
    }
}
