public import FormalSupport

/// A lexical token emitted by ``TLALexer``.
public struct TLAToken: Hashable, Sendable {
    public enum Kind: Hashable, Sendable {
        case moduleHeader
        case moduleEnd
        case keyword(String)
        case identifier(String)
        case integer(Int)
        case string(String)
        case define
        case and
        case or
        case not
        case implies
        case iff
        case eq
        case neq
        case lt
        case le
        case gt
        case ge
        case plus
        case minus
        case star
        case div
        case mod
        case dotDot
        case prime
        case mem
        case notMem
        case subseteq
        case union
        case intersect
        case setMinus
        case concat
        case exists
        case forall
        case lParen
        case rParen
        case lBrace
        case rBrace
        case lBracket
        case rBracket
        case box
        case lAngle
        case rAngle
        case comma
        case colon
        case dot
        case mapsTo
        case arrow
        case bang
        case eof
    }

    public let kind: Kind
    public let range: ByteRange

    public init(kind: Kind, range: ByteRange) {
        self.kind = kind
        self.range = range
    }
}
