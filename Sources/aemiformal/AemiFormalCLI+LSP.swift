internal import FormalLSP
internal import Foundation

extension AemiFormalCLI {
    static func runLSP() {
        var server = FormalLSPServer()
        var buffer = Data()
        let stdin = FileHandle.standardInput
        let stdout = FileHandle.standardOutput

        while true {
            let chunk = stdin.availableData
            if chunk.isEmpty { break }
            buffer.append(chunk)
            for message in FormalLSPTransport.drainMessages(from: &buffer) {
                for outgoing in server.handleJSONRPC(message) {
                    stdout.write(FormalLSPTransport.frame(outgoing))
                }
            }
        }
    }
}
