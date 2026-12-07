import McpProbeClassifier.Triple.«core-internal».shared.protocolEras.Triples.Defs

namespace McpProbeClassifier.«core-internal».shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev FIRST_MODERN_PROTOCOL_VERSION.requires (_ : FIRST_MODERN_PROTOCOL_VERSION.Pre) : Prop := True

@[simp] abbrev FIRST_MODERN_PROTOCOL_VERSION.ensures (_ : FIRST_MODERN_PROTOCOL_VERSION.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev FIRST_MODERN_PROTOCOL_VERSION.spec : Prop :=
  FIRST_MODERN_PROTOCOL_VERSION.triple (GF := GF) FIRST_MODERN_PROTOCOL_VERSION.requires FIRST_MODERN_PROTOCOL_VERSION.ensures

end

end McpProbeClassifier.«core-internal».shared.protocolEras
