import McpProbeClassifier.Triple.«core-internal».wire.codec.Triples.Defs

namespace McpProbeClassifier.«core-internal».wire.codec
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev MODERN_WIRE_REVISION.requires (_ : MODERN_WIRE_REVISION.Pre) : Prop := True

@[simp] abbrev MODERN_WIRE_REVISION.ensures (_ : MODERN_WIRE_REVISION.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev MODERN_WIRE_REVISION.spec : Prop :=
  MODERN_WIRE_REVISION.triple (GF := GF) MODERN_WIRE_REVISION.requires MODERN_WIRE_REVISION.ensures

end

end McpProbeClassifier.«core-internal».wire.codec
