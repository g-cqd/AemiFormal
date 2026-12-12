public import FormalSupport

/// Strictly iterative Wadler/Lindig width-aware pretty printer (ADR-0003: zero recursion, Roadmap 0040).
public enum PrettyRenderer {
    private enum Mode { case flat, broken }

    private struct Item {
        let indent: Int
        let mode: Mode
        let docID: Int
    }

    /// Renders `rootID` from `doc` within target `width` columns under an explicit `Budget`.
    public static func render(
        _ doc: PrettyDoc,
        root rootID: Int,
        width: Int = 80,
        budget: inout Budget
    ) throws(LimitError) -> String {
        let maxCol = max(1, width)
        var out = ""
        var col = 0
        var stack: [Item] = [Item(indent: 0, mode: .broken, docID: rootID)]

        while let item = stack.popLast() {
            try budget.consumeSteps(operation: "PrettyRenderer.render")
            guard item.docID >= 0, item.docID < doc.nodes.count else { continue }
            switch doc.nodes[item.docID] {
                case .empty:
                    break
                case .text(let s):
                    out.append(s)
                    col += s.count
                case .line(let flatText):
                    if item.mode == .flat {
                        out.append(flatText)
                        col += flatText.count
                    } else {
                        out.append("\n")
                        if item.indent > 0 { out.append(String(repeating: " ", count: item.indent)) }
                        col = item.indent
                    }
                case .hardline:
                    out.append("\n")
                    if item.indent > 0 { out.append(String(repeating: " ", count: item.indent)) }
                    col = item.indent
                case .concat(let lhs, let rhs):
                    stack.append(Item(indent: item.indent, mode: item.mode, docID: rhs))
                    stack.append(Item(indent: item.indent, mode: item.mode, docID: lhs))
                case .nest(let delta, let body):
                    stack.append(Item(indent: max(0, item.indent + delta), mode: item.mode, docID: body))
                case .group(let body):
                    let mode: Mode =
                        if item.mode == .flat {
                            .flat
                        } else if try fits(
                            doc,
                            remainingWidth: maxCol - col,
                            candidate: Item(indent: item.indent, mode: .flat, docID: body),
                            tail: stack,
                            budget: &budget
                        ) {
                            .flat
                        } else {
                            .broken
                        }
                    stack.append(Item(indent: item.indent, mode: mode, docID: body))
            }
        }
        return out
    }

    private static func fits(
        _ doc: PrettyDoc,
        remainingWidth: Int,
        candidate: Item,
        tail: [Item],
        budget: inout Budget
    ) throws(LimitError) -> Bool {
        var rem = remainingWidth
        var check: [Item] = [candidate]
        var tailIdx = tail.count - 1

        while rem >= 0 {
            try budget.consumeSteps(operation: "PrettyRenderer.fits")
            let next: Item
            if let top = check.popLast() {
                next = top
            } else if tailIdx >= 0 {
                next = tail[tailIdx]
                tailIdx -= 1
            } else {
                return true
            }
            guard next.docID >= 0, next.docID < doc.nodes.count else { continue }
            switch doc.nodes[next.docID] {
                case .empty: break
                case .text(let s): rem -= s.count
                case .line(let flatText):
                    guard next.mode == .flat else { return true }
                    rem -= flatText.count
                case .hardline:
                    return false
                case .concat(let l, let r):
                    check.append(Item(indent: next.indent, mode: next.mode, docID: r))
                    check.append(Item(indent: next.indent, mode: next.mode, docID: l))
                case .nest(let d, let b):
                    check.append(Item(indent: max(0, next.indent + d), mode: next.mode, docID: b))
                case .group(let b):
                    check.append(Item(indent: next.indent, mode: .flat, docID: b))
            }
        }
        return false
    }
}
