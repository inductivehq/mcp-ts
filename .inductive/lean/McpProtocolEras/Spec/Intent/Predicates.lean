import InductiveLean.JsString

namespace McpProtocolEras.Intent
open InductiveLean

/-- The first modern protocol version, `2026-07-28`, as UTF-16 code units. -/
def firstModernProtocolVersion : List UInt16 := utf16 "2026-07-28"

/-- A protocol version is modern when it is greater than or equal to `2026-07-28` in UTF-16
lexicographic order. -/
def IsModernEra (version : List UInt16) : Prop := firstModernProtocolVersion ≤ version

/-- A protocol version is legacy when it is strictly before `2026-07-28`. -/
def IsLegacyEra (version : List UInt16) : Prop := version < firstModernProtocolVersion

end McpProtocolEras.Intent

namespace McpProtocolEras.Intent

instance (version : List UInt16) : Decidable (IsModernEra version) :=
  inferInstanceAs (Decidable (firstModernProtocolVersion ≤ version))

instance (version : List UInt16) : Decidable (IsLegacyEra version) :=
  inferInstanceAs (Decidable (version < firstModernProtocolVersion))

/-- The result keeps exactly the legacy versions of the input, in the input's order. -/
def legacyVersionsInOrder (versions result : List (List UInt16)) : Prop :=
  result = versions.filter fun version => decide (IsLegacyEra version)

/-- The result keeps exactly the modern versions of the input, in the input's order. -/
def modernVersionsInOrder (versions result : List (List UInt16)) : Prop :=
  result = versions.filter fun version => decide (IsModernEra version)

end McpProtocolEras.Intent
