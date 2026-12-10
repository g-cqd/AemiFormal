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
    /// String literal.
    case litStr(String)
}
