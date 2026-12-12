internal import FormalKernels
public import FormalSupport

extension LeanExportParser {
    /// Streams a classic `lean4export` file in bounded chunks (zero full-file byte array and zero
    /// full-file `lineStarts` array), scaling cleanly to 100M-line / multi-gigabyte proofs.
    public static func parseClassicStream(
        readChunk: () throws(LeanError) -> [UInt8],
        budget: inout Budget
    ) throws(LeanError) -> LeanEnvironment {
        var state = ParseState()
        var buffer: [UInt8] = []
        buffer.reserveCapacity(512 * 1024)
        var tokens: [TokenSlice] = []
        tokens.reserveCapacity(12)
        var totalBytes = 0
        var lineNo = 0

        while true {
            let chunk = try readChunk()
            if chunk.isEmpty { break }
            totalBytes += chunk.count
            do { try budget.checkBytes(totalBytes, operation: "LeanExportParser.parseClassicStream") } catch {
                throw .limit(error)
            }
            buffer.append(contentsOf: chunk)

            // SIMD newline scan only over the current bounded buffer (~256-512 KB).
            let starts = ByteScanner.lineStarts(in: buffer)
            guard starts.count > 1 else { continue }
            let completeLines = starts.count - 1
            for i in 0 ..< completeLines {
                lineNo += 1
                if (lineNo & 1023) == 0 {
                    do { try budget.consumeSteps(1024, operation: "LeanExportParser.parseClassicStream") } catch {
                        throw .limit(error)
                    }
                }
                let ls = starts[i]
                let rawEnd = starts[i + 1] - 1
                let le = (rawEnd > ls && buffer[rawEnd - 1] == 0x0D) ? (rawEnd - 1) : rawEnd
                try parseClassicLine(
                    buffer,
                    start: ls,
                    end: le,
                    lineNo: lineNo,
                    tokens: &tokens,
                    state: &state,
                    budget: &budget
                )
            }
            let tailStart = starts[completeLines]
            if tailStart >= buffer.count {
                buffer.removeAll(keepingCapacity: true)
            } else {
                let remaining = buffer.count - tailStart
                for k in 0 ..< remaining { buffer[k] = buffer[tailStart + k] }
                buffer.removeLast(tailStart)
            }
        }
        if !buffer.isEmpty {
            lineNo += 1
            let le = (buffer.last == 0x0D) ? (buffer.count - 1) : buffer.count
            try parseClassicLine(
                buffer,
                start: 0,
                end: le,
                lineNo: lineNo,
                tokens: &tokens,
                state: &state,
                budget: &budget
            )
        }
        return state.env
    }
}
