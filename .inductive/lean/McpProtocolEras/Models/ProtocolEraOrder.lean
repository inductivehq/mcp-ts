namespace McpProtocolEras.Models

/-- The first modern protocol version, "2026-07-28", as UTF-16 code units. -/
def firstModernProtocolVersion : List UInt16 :=
  [0x32, 0x30, 0x32, 0x36, 0x2D, 0x30, 0x37, 0x2D, 0x32, 0x38]

/-- A version is modern when it is not before the first modern version in UTF-16 lexicographic order. -/
def isModernVersion (version : List UInt16) : Prop :=
  ¬ version < firstModernProtocolVersion

end McpProtocolEras.Models
