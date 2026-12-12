internal import LeanKernel

extension LeanPrimitives {
    static func evalString(name: String, args: [LeanValue]) throws(LeanRuntimeError) -> LeanValue? {
        switch name {
            case "String.append" where args.count == 2:
                return .string(try expectString(args[0]) + expectString(args[1]))
            case "String.length" where args.count == 1:
                return .nat(BigNat(UInt64(try expectString(args[0]).unicodeScalars.count)))
            case "String.utf8ByteSize" where args.count == 1:
                return .nat(BigNat(UInt64(try expectString(args[0]).utf8.count)))
            case "String.beq" where args.count == 2, "String.decEq" where args.count == 2:
                return .bool(try expectString(args[0]) == expectString(args[1]))
            default:
                return nil
        }
    }

    static func evalArray(name: String, args: [LeanValue]) throws(LeanRuntimeError) -> LeanValue? {
        switch name {
            case "Array.mkEmpty" where args.count == 1:
                return .array([])
            case "Array.size" where args.count == 1:
                return .nat(BigNat(UInt64(try expectArray(args[0]).count)))
            case "Array.push" where args.count == 2:
                var arr = try expectArray(args[0])
                arr.append(args[1])
                return .array(arr)
            case "Array.pop" where args.count == 1:
                var arr = try expectArray(args[0])
                if !arr.isEmpty { arr.removeLast() }
                return .array(arr)
            case "Array.get" where args.count == 2:
                let arr = try expectArray(args[0])
                let idx = Int(try expectUInt64(args[1]))
                guard idx >= 0 && idx < arr.count else { throw .outOfBounds(index: idx, count: arr.count) }
                return arr[idx]
            case "Array.set" where args.count == 3:
                var arr = try expectArray(args[0])
                let idx = Int(try expectUInt64(args[1]))
                guard idx >= 0 && idx < arr.count else { throw .outOfBounds(index: idx, count: arr.count) }
                arr[idx] = args[2]
                return .array(arr)
            case "Array.append" where args.count == 2:
                return .array(try expectArray(args[0]) + expectArray(args[1]))
            default:
                return nil
        }
    }

    static func evalByteArray(name: String, args: [LeanValue]) throws(LeanRuntimeError) -> LeanValue? {
        switch name {
            case "ByteArray.empty" where args.isEmpty:
                return .byteArray([])
            case "ByteArray.size" where args.count == 1:
                return .nat(BigNat(UInt64(try expectByteArray(args[0]).count)))
            case "ByteArray.push" where args.count == 2:
                var bs = try expectByteArray(args[0])
                bs.append(UInt8(truncatingIfNeeded: try expectUInt64(args[1])))
                return .byteArray(bs)
            case "ByteArray.get" where args.count == 2:
                let bs = try expectByteArray(args[0])
                let idx = Int(try expectUInt64(args[1]))
                guard idx >= 0 && idx < bs.count else { throw .outOfBounds(index: idx, count: bs.count) }
                return .scalar(UInt64(bs[idx]))
            default:
                return nil
        }
    }

    static func evalUInt64(name: String, args: [LeanValue]) throws(LeanRuntimeError) -> LeanValue? {
        switch name {
            case "UInt64.add" where args.count == 2:
                return .scalar(try expectUInt64(args[0]) &+ expectUInt64(args[1]))
            case "UInt64.sub" where args.count == 2:
                return .scalar(try expectUInt64(args[0]) &- expectUInt64(args[1]))
            case "UInt64.mul" where args.count == 2:
                return .scalar(try expectUInt64(args[0]) &* expectUInt64(args[1]))
            case "UInt64.div" where args.count == 2:
                let b = try expectUInt64(args[1])
                return .scalar(b == 0 ? 0 : try expectUInt64(args[0]) / b)
            case "UInt64.mod" where args.count == 2:
                let a = try expectUInt64(args[0])
                let b = try expectUInt64(args[1])
                return .scalar(b == 0 ? a : a % b)
            case "UInt64.decEq" where args.count == 2:
                return .bool(try expectUInt64(args[0]) == expectUInt64(args[1]))
            case "UInt64.decLt" where args.count == 2:
                return .bool(try expectUInt64(args[0]) < expectUInt64(args[1]))
            default:
                return nil
        }
    }

    static func evalIO(
        name: String,
        args: [LeanValue],
        heap: inout LeanRuntimeHeap
    ) throws(LeanRuntimeError) -> LeanValue? {
        switch name {
            case "IO.println" where args.count >= 1:
                let text =
                    if case .string(let s) = args[0] { s } else { args[0].description }
                heap.appendOutput(text)
                return .ctor(tag: 0, fields: [.unit, .unit], scalars: [])
            case "IO.mkRef" where args.count >= 1:
                let refVal = heap.allocRef(args[0])
                return .ctor(tag: 0, fields: [refVal, .unit], scalars: [])
            case "IO.Ref.get" where args.count >= 1:
                guard case .ref(let id) = args[0] else {
                    throw .typeMismatch(expected: "IO.Ref", actual: args[0].kindName)
                }
                return .ctor(tag: 0, fields: [try heap.readRef(id), .unit], scalars: [])
            case "IO.Ref.set" where args.count >= 2:
                guard case .ref(let id) = args[0] else {
                    throw .typeMismatch(expected: "IO.Ref", actual: args[0].kindName)
                }
                try heap.writeRef(id, value: args[1])
                return .ctor(tag: 0, fields: [.unit, .unit], scalars: [])
            default:
                return nil
        }
    }

    private static func expectString(_ val: LeanValue) throws(LeanRuntimeError) -> String {
        guard case .string(let s) = val else { throw .typeMismatch(expected: "String", actual: val.kindName) }
        return s
    }

    private static func expectArray(_ val: LeanValue) throws(LeanRuntimeError) -> [LeanValue] {
        guard case .array(let xs) = val else { throw .typeMismatch(expected: "Array", actual: val.kindName) }
        return xs
    }

    private static func expectByteArray(_ val: LeanValue) throws(LeanRuntimeError) -> [UInt8] {
        guard case .byteArray(let bs) = val else { throw .typeMismatch(expected: "ByteArray", actual: val.kindName) }
        return bs
    }
}
