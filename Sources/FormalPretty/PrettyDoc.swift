/// Flat arena-backed Wadler/Lindig document algebra (ADR-0003: zero indirect recursion, Roadmap 0040).
public struct PrettyDoc: Equatable, Sendable {
    public enum Node: Equatable, Sendable {
        case empty
        case text(String)
        case line(flatText: String)
        case hardline
        case concat(Int, Int)
        case nest(Int, Int)
        case group(Int)
    }

    public private(set) var nodes: [Node] = [.empty]

    public init() {}

    public var empty: Int { 0 }

    public mutating func text(_ s: String) -> Int {
        if s.isEmpty { return 0 }
        let id = nodes.count
        nodes.append(.text(s))
        return id
    }

    public mutating func line(flat: String = " ") -> Int {
        let id = nodes.count
        nodes.append(.line(flatText: flat))
        return id
    }

    public mutating func softline() -> Int { line(flat: "") }

    public mutating func hardline() -> Int {
        let id = nodes.count
        nodes.append(.hardline)
        return id
    }

    public mutating func concat(_ lhs: Int, _ rhs: Int) -> Int {
        if lhs == 0 { return rhs }
        if rhs == 0 { return lhs }
        let id = nodes.count
        nodes.append(.concat(lhs, rhs))
        return id
    }

    public mutating func concatAll(_ items: [Int]) -> Int {
        var acc = 0
        for item in items { acc = concat(acc, item) }
        return acc
    }

    public mutating func nest(_ indent: Int, _ body: Int) -> Int {
        let id = nodes.count
        nodes.append(.nest(indent, body))
        return id
    }

    public mutating func group(_ body: Int) -> Int {
        let id = nodes.count
        nodes.append(.group(body))
        return id
    }

    public mutating func join(_ items: [Int], separator: Int) -> Int {
        guard let first = items.first else { return 0 }
        var acc = first
        for i in 1 ..< items.count {
            acc = concat(acc, concat(separator, items[i]))
        }
        return acc
    }
}
