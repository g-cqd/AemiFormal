/// Binary max-heap keyed by VSIDS variable activity for O(log V) decision variable selection.
struct VSIDSHeap: Sendable {
    private var heap: [Int] = []
    private var pos: [Int] = []
    var activity: [Double] = []
    var bumpAmount: Double = 1.0

    mutating func ensureVariable(_ v: Int) {
        while activity.count <= v {
            let idx = activity.count
            activity.append(0.0)
            pos.append(-1)
            insert(idx)
        }
    }

    mutating func bump(_ v: Int) {
        activity[v] += bumpAmount
        if activity[v] > 1e100 {
            for i in 0 ..< activity.count { activity[i] *= 1e-100 }
            bumpAmount *= 1e-100
        }
        if pos[v] >= 0 { siftUp(pos[v]) }
    }

    mutating func decay() {
        bumpAmount *= (1.0 / 0.95)
    }

    mutating func insert(_ v: Int) {
        guard pos[v] < 0 else { return }
        let idx = heap.count
        pos[v] = idx
        heap.append(v)
        siftUp(idx)
    }

    mutating func popMax() -> Int? {
        guard !heap.isEmpty else { return nil }
        let top = heap[0]
        let last = heap.removeLast()
        pos[top] = -1
        if !heap.isEmpty {
            heap[0] = last
            pos[last] = 0
            siftDown(0)
        }
        return top
    }

    private mutating func siftUp(_ start: Int) {
        var i = start
        let v = heap[i]
        let act = activity[v]
        while i > 0 {
            let p = (i - 1) >> 1
            let pv = heap[p]
            if activity[pv] >= act { break }
            heap[i] = pv
            pos[pv] = i
            i = p
        }
        heap[i] = v
        pos[v] = i
    }

    private mutating func siftDown(_ start: Int) {
        var i = start
        let n = heap.count
        let v = heap[i]
        let act = activity[v]
        while true {
            let l = (i << 1) + 1
            if l >= n { break }
            let r = l + 1
            let best = (r < n && activity[heap[r]] > activity[heap[l]]) ? r : l
            let bv = heap[best]
            if act >= activity[bv] { break }
            heap[i] = bv
            pos[bv] = i
            i = best
        }
        heap[i] = v
        pos[v] = i
    }
}
