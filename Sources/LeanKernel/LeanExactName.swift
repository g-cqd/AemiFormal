/// Byte-exact UTF-8 string key for Lean declaration/universe dictionaries so Swift's Unicode
/// canonical equivalence (`"A\u{00E9}" == "Ae\u{0301}"`) never merges distinct Lean names (Report #21 §1).
internal struct LeanExactName: Hashable, Sendable {
    let raw: String
    init(_ raw: String) { self.raw = raw }

    static func == (lhs: LeanExactName, rhs: LeanExactName) -> Bool {
        leanExactStringEquals(lhs.raw, rhs.raw)
    }

    func hash(into hasher: inout Hasher) {
        leanHashExactString(raw, into: &hasher)
    }
}
