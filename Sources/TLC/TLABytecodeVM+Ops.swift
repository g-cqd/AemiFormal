internal import TLACore

extension TLABytecodeVM {
    // swiftlint:disable:next cyclomatic_complexity
    mutating func executeExtended(_ op: TLABytecodeOp, ip: inout Int) throws(TLAError) {
        switch op {
            case .unary(let uop):
                guard let v = valueStack.popLast() else { throw .evalError("stack underflow in unary") }
                valueStack.append(try helper.applyUnary(uop, v))
            case .binary(let bop):
                guard let rhs = valueStack.popLast(), let lhs = valueStack.popLast() else {
                    throw .evalError("stack underflow in binary")
                }
                valueStack.append(try helper.applyBinary(bop, lhs, rhs))
            case .makeSet(let count):
                let elems = try popCount(count)
                valueStack.append(.makeSet(elems))
            case .makeTuple(let count):
                let elems = try popCount(count)
                valueStack.append(.tuple(elems))
            case .makeRecord(let keys):
                let vals = try popCount(keys.count)
                valueStack.append(.makeRecord(Array(zip(keys, vals))))
            case .makeFuncSet:
                guard case .set(let cod) = valueStack.popLast(), case .set(let dom) = valueStack.popLast() else {
                    throw .evalError("`[D -> C]` requires sets")
                }
                valueStack.append(.funcSet(domain: dom, codomain: cod))
            case .funcApply:
                guard let key = valueStack.popLast(), let base = valueStack.popLast() else {
                    throw .evalError("stack underflow in funcApply")
                }
                valueStack.append(try helper.applyFuncLookup(base: base, key: key))
            case .funcExcept:
                guard let val = valueStack.popLast(), let key = valueStack.popLast(), let base = valueStack.popLast()
                else { throw .evalError("stack underflow in funcExcept") }
                valueStack.append(try helper.applyFuncExcept(base: base, key: key, value: val))
            case .fieldAccess(let field):
                guard let base = valueStack.popLast() else { throw .evalError("stack underflow in fieldAccess") }
                valueStack.append(try helper.applyFuncLookup(base: base, key: .string(field)))
            case .iterBegin(let kind, let localSlot, let endTarget):
                try executeIterBegin(kind: kind, localSlot: localSlot, endTarget: endTarget, ip: &ip)
            case .iterStep(let bodyTarget):
                try executeIterStep(bodyTarget: bodyTarget, ip: &ip)
            case .callBuiltin(let name, let count):
                let args = try popCount(count)
                guard let res = try helper.applySequenceBuiltin(name: name, args: args) else {
                    throw .evalError("undefined operator `\(name)`")
                }
                valueStack.append(res)
            case .evalError(let msg):
                throw .evalError(msg)
            default:
                break
        }
    }

    private mutating func executeIterBegin(
        kind: TLABytecodeOp.IterKind,
        localSlot: Int,
        endTarget: Int,
        ip: inout Int
    ) throws(TLAError) {
        guard case .set(let elems) = valueStack.popLast() else {
            throw .evalError("domain must be a set")
        }
        if elems.isEmpty {
            switch kind {
                case .exists: valueStack.append(.bool(false))
                case .forall: valueStack.append(.bool(true))
                case .choose: throw .evalError("CHOOSE over empty domain")
                case .setFilter: valueStack.append(.set([]))
                case .funcBuild: valueStack.append(.function([]))
            }
            ip = endTarget
            return
        }
        locals[localSlot] = elems[0]
        iterStack.append(
            IterFrame(kind: kind, localSlot: localSlot, elements: elems, index: 0, endTarget: endTarget, acc: [])
        )
    }

    private mutating func executeIterStep(bodyTarget: Int, ip: inout Int) throws(TLAError) {
        guard var frame = iterStack.popLast(), let bodyVal = valueStack.popLast() else {
            throw .evalError("iterStep frame underflow")
        }
        let currentElem = frame.elements[frame.index]
        switch frame.kind {
            case .exists:
                guard case .bool(let b) = bodyVal else { throw .evalError("\\E body must be Bool") }
                if b {
                    valueStack.append(.bool(true))
                    ip = frame.endTarget
                    return
                }
            case .forall:
                guard case .bool(let b) = bodyVal else { throw .evalError("\\A body must be Bool") }
                if !b {
                    valueStack.append(.bool(false))
                    ip = frame.endTarget
                    return
                }
            case .choose:
                guard case .bool(let b) = bodyVal else { throw .evalError("CHOOSE predicate must be Bool") }
                if b {
                    valueStack.append(currentElem)
                    ip = frame.endTarget
                    return
                }
            case .setFilter:
                guard case .bool(let b) = bodyVal else { throw .evalError("set filter predicate must be Bool") }
                if b { frame.acc.append((currentElem, currentElem)) }
            case .funcBuild:
                frame.acc.append((currentElem, bodyVal))
        }
        frame.index += 1
        if frame.index < frame.elements.count {
            locals[frame.localSlot] = frame.elements[frame.index]
            iterStack.append(frame)
            ip = bodyTarget
        } else {
            switch frame.kind {
                case .exists: valueStack.append(.bool(false))
                case .forall: valueStack.append(.bool(true))
                case .choose: throw .evalError("CHOOSE found no satisfying element")
                case .setFilter: valueStack.append(.makeSet(frame.acc.map(\.0)))
                case .funcBuild: valueStack.append(.makeFunction(frame.acc))
            }
        }
    }

    private mutating func popCount(_ count: Int) throws(TLAError) -> [TLAValue] {
        guard valueStack.count >= count else { throw .evalError("bytecode stack underflow") }
        let start = valueStack.count - count
        let slice = Array(valueStack[start...])
        valueStack.removeLast(count)
        return slice
    }
}
