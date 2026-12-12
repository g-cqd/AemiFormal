/// Collection of Lean 4 IR declarations executable by ``LeanIRInterpreter``.
public struct LeanIRModule: Equatable, Sendable {
    public private(set) var decls: [String: LeanIRDecl]

    public init(decls: [LeanIRDecl] = []) {
        var map: [String: LeanIRDecl] = [:]
        for d in decls { map[d.name] = d }
        self.decls = map
    }

    public mutating func add(_ decl: LeanIRDecl) {
        decls[decl.name] = decl
    }
}
