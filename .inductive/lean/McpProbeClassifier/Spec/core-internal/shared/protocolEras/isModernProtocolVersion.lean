import McpProbeClassifier.Triple.«core-internal».shared.protocolEras.Triples.Defs

namespace McpProbeClassifier.«core-internal».shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev isModernProtocolVersion.requires (_ : isModernProtocolVersion.Pre) : Prop := True

@[simp] abbrev isModernProtocolVersion.ensures (_ : isModernProtocolVersion.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev isModernProtocolVersion.spec : Prop :=
  isModernProtocolVersion.triple (GF := GF) isModernProtocolVersion.requires isModernProtocolVersion.ensures

end

end McpProbeClassifier.«core-internal».shared.protocolEras
