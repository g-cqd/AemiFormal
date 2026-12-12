public import Foundation

/// Framing utilities for standard LSP `Content-Length: N\r\n\r\n` stdio streams (Roadmap 0028).
public enum FormalLSPTransport {
    /// Frames a JSON-RPC UTF-8 payload with the standard LSP `Content-Length` header.
    public static func frame(_ payload: Data) -> Data {
        let header = Data("Content-Length: \(payload.count)\r\n\r\n".utf8)
        var out = Data(capacity: header.count + payload.count)
        out.append(header)
        out.append(payload)
        return out
    }

    /// Extracts all complete LSP-framed JSON payloads from `buffer`, mutating `buffer` to drop
    /// consumed bytes while retaining any trailing partial frame.
    public static func drainMessages(from buffer: inout Data) -> [Data] {
        var messages: [Data] = []
        let separator = Data([0x0D, 0x0A, 0x0D, 0x0A])  // \r\n\r\n
        while let sepRange = buffer.range(of: separator) {
            let headerData = buffer[buffer.startIndex ..< sepRange.lowerBound]
            guard let headerStr = String(data: headerData, encoding: .utf8),
                let contentLength = parseContentLength(headerStr)
            else {
                buffer.removeAll()
                break
            }
            guard isValidContentLength(contentLength, maxBytes: 64 * 1024 * 1024) else {
                buffer.removeAll()
                break
            }
            let bodyStart = sepRange.upperBound
            let bodyEnd = bodyStart + contentLength
            guard bodyEnd <= buffer.endIndex else { break }
            messages.append(Data(buffer[bodyStart ..< bodyEnd]))
            buffer.removeSubrange(buffer.startIndex ..< bodyEnd)
        }
        return messages
    }

    /// @fc:proof realizes smt2:isValidContentLength
    /// @fc:spec requires: maxBytes >= 0
    /// @fc:spec ensures: implies(result, length >= 0 && length <= maxBytes)
    /// @fc:spec ensures: implies(length < 0 || length > maxBytes, !result)
    public static func isValidContentLength(_ length: Int, maxBytes: Int) -> Bool {
        length >= 0 && length <= maxBytes
    }

    private static func parseContentLength(_ header: String) -> Int? {
        for rawLine in header.split(separator: "\n") {
            let line = rawLine.trimmingCharacters(in: .whitespacesAndNewlines)
            if line.lowercased().hasPrefix("content-length:") {
                let value = line.dropFirst("content-length:".count).trimmingCharacters(in: .whitespaces)
                return Int(value)
            }
        }
        return nil
    }
}
