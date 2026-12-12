/// External or internal formal verification oracle tool (Roadmap 0043).
public enum OracleToolKind: String, Codable, Equatable, Sendable {
    case javaTLC
    case sanyXML
    case z3
    case lean
    case aemiFormalTLC
    case aemiFormalSMT
}
