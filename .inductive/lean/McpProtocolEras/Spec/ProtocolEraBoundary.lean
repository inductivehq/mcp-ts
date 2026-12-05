namespace McpProtocolEras

/-- The UTF-16 code units of the first modern protocol version, "2026-07-28". -/
def firstModernProtocolVersion : List UInt16 :=
  [0x32, 0x30, 0x32, 0x36, 0x2D, 0x30, 0x37, 0x2D, 0x32, 0x38]

/-- A protocol version is modern when it is at least "2026-07-28" in UTF-16 lexicographic order. -/
@[reducible] def IsModernProtocolVersion (version : List UInt16) : Prop :=
  firstModernProtocolVersion ≤ version

end McpProtocolEras
