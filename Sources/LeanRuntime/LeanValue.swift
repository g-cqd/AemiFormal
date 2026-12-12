public import LeanKernel

/// Lean 4 runtime value model matching `lean.h` object/scalar semantics (Roadmap 0021).
///
/// Equality and hashing are implemented with an explicit work stack (zero host recursion, ADR-0003).
public enum LeanValue: Hashable, Sendable, CustomStringConvertible {
    case scalar(UInt64)
    case nat(BigNat)
    case int(negative: Bool, magnitude: BigNat)
    case string(String)
    case byteArray([UInt8])
    case array([LeanValue])
    case ctor(tag: UInt8, fields: [LeanValue], scalars: [UInt8])
    case closure(fn: String, arity: Int, captured: [LeanValue])
    case thunk(fn: String, captured: [LeanValue], cacheID: Int?)
    case ref(Int)

    public static let unit = LeanValue.scalar(0)
    public static let boolFalse = LeanValue.scalar(0)
    public static let boolTrue = LeanValue.scalar(1)

    public static func bool(_ value: Bool) -> LeanValue {
        value ? .boolTrue : .boolFalse
    }

    public static func int(_ value: Int64) -> LeanValue {
        if value < 0 {
            let mag = UInt64(bitPattern: value == Int64.min ? value : -value)
            return .int(negative: true, magnitude: BigNat(mag))
        }
        return .int(negative: false, magnitude: BigNat(UInt64(value)))
    }

    /// Constructor tag (`lean_obj_tag`): scalar value for unboxed scalars, or `tag` for `ctor`.
    public var objTag: UInt8 {
        switch self {
            case .scalar(let s): return UInt8(truncatingIfNeeded: s)
            case .ctor(let tag, _, _): return tag
            case .nat(let n): return n.isZero ? 0 : 1
            default: return 0
        }
    }

    public var kindName: String {
        switch self {
            case .scalar: return "scalar"
            case .nat: return "Nat"
            case .int: return "Int"
            case .string: return "String"
            case .byteArray: return "ByteArray"
            case .array: return "Array"
            case .ctor: return "ctor"
            case .closure: return "closure"
            case .thunk: return "thunk"
            case .ref: return "IO.Ref"
        }
    }

    public var asNat: BigNat? {
        switch self {
            case .nat(let n): return n
            case .scalar(let s): return BigNat(s)
            default: return nil
        }
    }

    public var asUInt64: UInt64? {
        switch self {
            case .scalar(let s): return s
            case .nat(let n): return n.uint64Value
            default: return nil
        }
    }

    /// Iterative structural equality (zero recursion).
    public static func == (lhs: LeanValue, rhs: LeanValue) -> Bool {
        var stack: [(LeanValue, LeanValue)] = [(lhs, rhs)]
        while let (a, b) = stack.popLast() {
            switch (a, b) {
                case (.scalar(let x), .scalar(let y)):
                    if x != y { return false }
                case (.nat(let x), .nat(let y)):
                    if x != y { return false }
                case (.int(let nx, let mx), .int(let ny, let my)):
                    if nx != ny || mx != my { return false }
                case (.string(let x), .string(let y)):
                    if x != y { return false }
                case (.byteArray(let x), .byteArray(let y)):
                    if x != y { return false }
                case (.ref(let x), .ref(let y)):
                    if x != y { return false }
                case (.array(let xs), .array(let ys)):
                    if xs.count != ys.count { return false }
                    for i in 0 ..< xs.count { stack.append((xs[i], ys[i])) }
                case (.ctor(let tx, let fx, let sx), .ctor(let ty, let fy, let sy)):
                    if tx != ty || sx != sy || fx.count != fy.count { return false }
                    for i in 0 ..< fx.count { stack.append((fx[i], fy[i])) }
                case (.closure(let fx, let ax, let cx), .closure(let fy, let ay, let cy)):
                    if fx != fy || ax != ay || cx.count != cy.count { return false }
                    for i in 0 ..< cx.count { stack.append((cx[i], cy[i])) }
                case (.thunk(let fx, let cx, let ix), .thunk(let fy, let cy, let iy)):
                    if fx != fy || ix != iy || cx.count != cy.count { return false }
                    for i in 0 ..< cx.count { stack.append((cx[i], cy[i])) }
                default:
                    return false
            }
        }
        return true
    }

    /// Iterative hashing (zero recursion).
    public func hash(into hasher: inout Hasher) {
        var stack: [LeanValue] = [self]
        while let cur = stack.popLast() {
            switch cur {
                case .scalar(let s):
                    hasher.combine(0 as UInt8)
                    hasher.combine(s)
                case .nat(let n):
                    hasher.combine(1 as UInt8)
                    hasher.combine(n)
                case .int(let neg, let mag):
                    hasher.combine(2 as UInt8)
                    hasher.combine(neg)
                    hasher.combine(mag)
                case .string(let s):
                    hasher.combine(3 as UInt8)
                    hasher.combine(s)
                case .byteArray(let bs):
                    hasher.combine(4 as UInt8)
                    hasher.combine(bs)
                case .array(let xs):
                    hasher.combine(5 as UInt8)
                    hasher.combine(xs.count)
                    for x in xs.reversed() { stack.append(x) }
                case .ctor(let tag, let fs, let ss):
                    hasher.combine(6 as UInt8)
                    hasher.combine(tag)
                    hasher.combine(ss)
                    hasher.combine(fs.count)
                    for f in fs.reversed() { stack.append(f) }
                case .closure(let fn, let arity, let cap):
                    hasher.combine(7 as UInt8)
                    hasher.combine(fn)
                    hasher.combine(arity)
                    hasher.combine(cap.count)
                    for c in cap.reversed() { stack.append(c) }
                case .thunk(let fn, let cap, let cid):
                    hasher.combine(8 as UInt8)
                    hasher.combine(fn)
                    hasher.combine(cid)
                    for c in cap.reversed() { stack.append(c) }
                case .ref(let id):
                    hasher.combine(9 as UInt8)
                    hasher.combine(id)
            }
        }
    }

    public var description: String {
        switch self {
            case .scalar(let s): return "#\(s)"
            case .nat(let n): return n.decimalDescription
            case .int(let neg, let mag):
                return neg && !mag.isZero ? "-\(mag.decimalDescription)" : mag.decimalDescription
            case .string(let s): return "\"\(s)\""
            case .byteArray(let bs): return "ByteArray(\(bs.count))"
            case .array(let xs): return "#[\(xs.count) elems]"
            case .ctor(let tag, let fs, _): return "ctor_\(tag)(\(fs.count) fields)"
            case .closure(let fn, let arity, let cap): return "closure(\(fn), \(cap.count)/\(arity))"
            case .thunk(let fn, _, _): return "thunk(\(fn))"
            case .ref(let id): return "ref(\(id))"
        }
    }
}
