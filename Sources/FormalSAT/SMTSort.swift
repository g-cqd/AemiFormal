/// SMT-LIB2 sort for `QF_BV`, `QF_ABV`, `QF_UF`, and `QF_AUFBV` (non-recursive, ADR-0003).
public enum SMTSort: Hashable, Sendable {
    /// Non-recursive scalar sort usable as array index or element sort.
    public enum ScalarSort: Hashable, Sendable {
        case bool
        case bitVec(Int)

        public var asSort: SMTSort {
            switch self {
                case .bool: return .bool
                case .bitVec(let w): return .bitVec(w)
            }
        }
    }

    case bool
    case bitVec(Int)
    case array(index: ScalarSort, element: ScalarSort)

    public var asScalar: ScalarSort? {
        switch self {
            case .bool: return .bool
            case .bitVec(let w): return .bitVec(w)
            case .array: return nil
        }
    }
}
