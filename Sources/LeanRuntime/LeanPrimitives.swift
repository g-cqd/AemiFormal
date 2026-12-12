internal import LeanKernel

/// Implementation of core Lean 4 runtime primitives matching `lean.h` specifications (Roadmap 0021).
public enum LeanPrimitives {
    /// @fc:proof realizes smt2:isValidArrayIndex
    /// @fc:spec requires: count >= 0
    /// @fc:spec ensures: implies(result, index >= 0 && index < count)
    /// @fc:spec ensures: implies(index < 0 || index >= count, !result)
    public static func isValidArrayIndex(_ index: Int, count: Int) -> Bool {
        index >= 0 && index < count
    }

    /// Evaluates a built-in runtime primitive if `name` is known; returns `nil` for user-defined functions.
    public static func tryEvaluate(
        name: String,
        args: [LeanValue],
        heap: inout LeanRuntimeHeap
    ) throws(LeanRuntimeError) -> LeanValue? {
        if name.hasPrefix("Nat.") { return try evalNat(name: name, args: args) }
        if name.hasPrefix("Int.") { return try evalInt(name: name, args: args) }
        if name.hasPrefix("String.") { return try evalString(name: name, args: args) }
        if name.hasPrefix("Array.") { return try evalArray(name: name, args: args) }
        if name.hasPrefix("ByteArray.") { return try evalByteArray(name: name, args: args) }
        if name.hasPrefix("UInt64.") { return try evalUInt64(name: name, args: args) }
        if name.hasPrefix("IO.") { return try evalIO(name: name, args: args, heap: &heap) }
        if name == "Bool.not", args.count == 1 {
            return .bool(args[0].objTag == 0)
        }
        return nil
    }

    private static func evalNat(name: String, args: [LeanValue]) throws(LeanRuntimeError) -> LeanValue? {
        switch name {
            case "Nat.succ" where args.count == 1:
                return .nat(try expectNat(args[0]).succ())
            case "Nat.pred" where args.count == 1:
                return .nat(try expectNat(args[0]).pred())
            case "Nat.add" where args.count == 2:
                return .nat(try expectNat(args[0]).add(expectNat(args[1])))
            case "Nat.sub" where args.count == 2:
                return .nat(try expectNat(args[0]).sub(expectNat(args[1])))
            case "Nat.mul" where args.count == 2:
                return .nat(try expectNat(args[0]).mul(expectNat(args[1])))
            case "Nat.div" where args.count == 2:
                let b = try expectNat(args[1])
                return b.isZero ? .nat(.zero) : .nat(try expectNat(args[0]).divMod(b).quotient)
            case "Nat.mod" where args.count == 2:
                let a = try expectNat(args[0])
                let b = try expectNat(args[1])
                return b.isZero ? .nat(a) : .nat(a.divMod(b).remainder)
            case "Nat.pow" where args.count == 2:
                guard let res = try expectNat(args[0]).pow(expectNat(args[1])) else {
                    throw .panic("Nat.pow exponent too large")
                }
                return .nat(res)
            case "Nat.beq" where args.count == 2, "Nat.decEq" where args.count == 2:
                return .bool(try expectNat(args[0]) == expectNat(args[1]))
            case "Nat.ble" where args.count == 2, "Nat.decLe" where args.count == 2:
                return .bool(try expectNat(args[0]) <= expectNat(args[1]))
            case "Nat.blt" where args.count == 2, "Nat.decLt" where args.count == 2:
                return .bool(try expectNat(args[0]) < expectNat(args[1]))
            case "Nat.land" where args.count == 2:
                return .nat(try expectNat(args[0]).land(expectNat(args[1])))
            case "Nat.lor" where args.count == 2:
                return .nat(try expectNat(args[0]).lor(expectNat(args[1])))
            case "Nat.xor" where args.count == 2:
                return .nat(try expectNat(args[0]).xor(expectNat(args[1])))
            case "Nat.repr" where args.count == 1:
                return .string(try expectNat(args[0]).decimalDescription)
            default:
                return nil
        }
    }

    private static func evalInt(name: String, args: [LeanValue]) throws(LeanRuntimeError) -> LeanValue? {
        switch name {
            case "Int.ofNat" where args.count == 1:
                return .int(negative: false, magnitude: try expectNat(args[0]))
            case "Int.neg" where args.count == 1:
                let (neg, mag) = try expectInt(args[0])
                return .int(negative: !mag.isZero && !neg, magnitude: mag)
            case "Int.add" where args.count == 2:
                return addSigned(try expectInt(args[0]), try expectInt(args[1]))
            case "Int.sub" where args.count == 2:
                let (ny, my) = try expectInt(args[1])
                return addSigned(try expectInt(args[0]), (!my.isZero && !ny, my))
            case "Int.mul" where args.count == 2:
                let (nx, mx) = try expectInt(args[0])
                let (ny, my) = try expectInt(args[1])
                let prod = mx.mul(my)
                return .int(negative: (nx != ny) && !prod.isZero, magnitude: prod)
            case "Int.decEq" where args.count == 2:
                let (nx, mx) = try expectInt(args[0])
                let (ny, my) = try expectInt(args[1])
                return .bool(nx == ny && mx == my)
            default:
                return nil
        }
    }

    private static func addSigned(_ lhs: (Bool, BigNat), _ rhs: (Bool, BigNat)) -> LeanValue {
        let (nx, mx) = lhs
        let (ny, my) = rhs
        if nx == ny {
            let sum = mx.add(my)
            return .int(negative: nx && !sum.isZero, magnitude: sum)
        }
        if mx >= my {
            let diff = mx.sub(my)
            return .int(negative: nx && !diff.isZero, magnitude: diff)
        }
        let diff = my.sub(mx)
        return .int(negative: ny && !diff.isZero, magnitude: diff)
    }

    static func expectNat(_ val: LeanValue) throws(LeanRuntimeError) -> BigNat {
        guard let n = val.asNat else { throw .typeMismatch(expected: "Nat", actual: val.kindName) }
        return n
    }

    static func expectInt(_ val: LeanValue) throws(LeanRuntimeError) -> (Bool, BigNat) {
        switch val {
            case .int(let neg, let mag): return (neg, mag)
            case .nat(let n): return (false, n)
            case .scalar(let s): return (false, BigNat(s))
            default: throw .typeMismatch(expected: "Int", actual: val.kindName)
        }
    }

    static func expectUInt64(_ val: LeanValue) throws(LeanRuntimeError) -> UInt64 {
        guard let u = val.asUInt64 else { throw .typeMismatch(expected: "UInt64", actual: val.kindName) }
        return u
    }
}
