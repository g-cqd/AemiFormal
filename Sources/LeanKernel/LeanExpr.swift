/// Exact UTF-8 / Unicode-scalar equality for Lean identifiers and string literals.
///
/// Swift's `String.==` uses Unicode canonical equivalence (`"\u{00E9}" == "e\u{0301}"`), which is
/// unsound in Lean's kernel because string literals expand scalar-by-scalar to `List Char`
/// (Report #20 §1).
@inline(__always)
internal func leanExactStringEquals(_ lhs: String, _ rhs: String) -> Bool {
    lhs.utf8.elementsEqual(rhs.utf8)
}

/// Byte-exact element-wise equality of two name lists (Swift `[String] ==` uses canonical equivalence).
internal func leanExactStringsEqual(_ lhs: [String], _ rhs: [String]) -> Bool {
    lhs.count == rhs.count && zip(lhs, rhs).allSatisfy { leanExactStringEquals($0, $1) }
}

@inline(__always)
internal func leanHashExactString(_ value: String, into hasher: inout Hasher) {
    hasher.combine(value.utf8.count)
    for byte in value.utf8 { hasher.combine(byte) }
}

/// A Lean 4 core Calculus of Inductive Constructions expression stored in a flat arena.
///
/// Child expressions and universe levels are referenced by integer arena IDs so structural
/// sharing is compact and all traversals stay strictly iterative (ADR-0003).
public enum LeanExpr: Hashable, Sendable {
    public enum BinderInfo: String, Hashable, Sendable {
        case `default` = "default"
        case implicit = "implicit"
        case strictImplicit = "strictImplicit"
        case instImplicit = "instImplicit"
    }

    /// Bound variable using de Bruijn index (`0` = innermost binder).
    case bvar(Int)
    /// Local free variable introduced during type checking when opening a binder.
    case fvar(id: Int, name: String, type: Int)
    /// Universe sort `Sort u` (`Sort 0` = `Prop`, `Sort 1` = `Type 0`).
    case sort(level: Int)
    /// Constant reference `name.{levels...}`.
    case const(name: String, levels: [Int])
    /// Function application `fn arg`.
    case app(fn: Int, arg: Int)
    /// Lambda abstraction `fun (name : domain) => body`.
    case lam(name: String, domain: Int, body: Int, info: BinderInfo)
    /// Dependent product `(name : domain) -> body` (`Pi` / `ForallE`).
    case forallE(name: String, domain: Int, body: Int, info: BinderInfo)
    /// Local let binding `let name : type := value; body`.
    case letE(name: String, type: Int, value: Int, body: Int)
    /// Structure field projection `structExpr.index` for structure `typeName` (`#EJ`).
    case proj(typeName: String, index: Int, structExpr: Int)
    /// Natural number literal (arbitrary precision, supporting `2^64` and beyond).
    case litNat(BigNat)
    /// String literal (compared and hashed by exact Unicode scalar / UTF-8 bytes, never NFC/NFD).
    case litStr(String)

    public static func == (lhs: LeanExpr, rhs: LeanExpr) -> Bool {
        switch (lhs, rhs) {
            case (.bvar(let a), .bvar(let b)): a == b
            case (.fvar(let i1, let n1, let t1), .fvar(let i2, let n2, let t2)):
                i1 == i2 && t1 == t2 && leanExactStringEquals(n1, n2)
            case (.sort(let a), .sort(let b)): a == b
            case (.const(let n1, let l1), .const(let n2, let l2)):
                l1 == l2 && leanExactStringEquals(n1, n2)
            case (.app(let f1, let a1), .app(let f2, let a2)): f1 == f2 && a1 == a2
            case (.lam(let n1, let d1, let b1, let i1), .lam(let n2, let d2, let b2, let i2)):
                d1 == d2 && b1 == b2 && i1 == i2 && leanExactStringEquals(n1, n2)
            case (.forallE(let n1, let d1, let b1, let i1), .forallE(let n2, let d2, let b2, let i2)):
                d1 == d2 && b1 == b2 && i1 == i2 && leanExactStringEquals(n1, n2)
            case (.letE(let n1, let t1, let v1, let b1), .letE(let n2, let t2, let v2, let b2)):
                t1 == t2 && v1 == v2 && b1 == b2 && leanExactStringEquals(n1, n2)
            case (.proj(let t1, let i1, let s1), .proj(let t2, let i2, let s2)):
                i1 == i2 && s1 == s2 && leanExactStringEquals(t1, t2)
            case (.litNat(let a), .litNat(let b)): a == b
            case (.litStr(let a), .litStr(let b)): leanExactStringEquals(a, b)
            default: false
        }
    }

    public func hash(into hasher: inout Hasher) {
        switch self {
            case .bvar(let i):
                hasher.combine(UInt8(0))
                hasher.combine(i)
            case .fvar(let id, let name, let type):
                hasher.combine(UInt8(1))
                hasher.combine(id)
                hasher.combine(type)
                leanHashExactString(name, into: &hasher)
            case .sort(let level):
                hasher.combine(UInt8(2))
                hasher.combine(level)
            case .const(let name, let levels):
                hasher.combine(UInt8(3))
                leanHashExactString(name, into: &hasher)
                hasher.combine(levels)
            case .app(let fn, let arg):
                hasher.combine(UInt8(4))
                hasher.combine(fn)
                hasher.combine(arg)
            case .lam(let name, let domain, let body, let info):
                hasher.combine(UInt8(5))
                leanHashExactString(name, into: &hasher)
                hasher.combine(domain)
                hasher.combine(body)
                hasher.combine(info)
            case .forallE(let name, let domain, let body, let info):
                hasher.combine(UInt8(6))
                leanHashExactString(name, into: &hasher)
                hasher.combine(domain)
                hasher.combine(body)
                hasher.combine(info)
            case .letE(let name, let type, let value, let body):
                hasher.combine(UInt8(7))
                leanHashExactString(name, into: &hasher)
                hasher.combine(type)
                hasher.combine(value)
                hasher.combine(body)
            case .proj(let typeName, let index, let structExpr):
                hasher.combine(UInt8(8))
                leanHashExactString(typeName, into: &hasher)
                hasher.combine(index)
                hasher.combine(structExpr)
            case .litNat(let n):
                hasher.combine(UInt8(9))
                hasher.combine(n)
            case .litStr(let s):
                hasher.combine(UInt8(10))
                leanHashExactString(s, into: &hasher)
        }
    }
}
