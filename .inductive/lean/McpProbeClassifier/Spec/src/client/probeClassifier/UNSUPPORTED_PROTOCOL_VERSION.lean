import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev UNSUPPORTED_PROTOCOL_VERSION.requires (_ : UNSUPPORTED_PROTOCOL_VERSION.Pre) : Prop := True

@[simp] abbrev UNSUPPORTED_PROTOCOL_VERSION.ensures (_ : UNSUPPORTED_PROTOCOL_VERSION.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev UNSUPPORTED_PROTOCOL_VERSION.spec : Prop :=
  UNSUPPORTED_PROTOCOL_VERSION.triple (GF := GF) UNSUPPORTED_PROTOCOL_VERSION.requires UNSUPPORTED_PROTOCOL_VERSION.ensures

end

end McpProbeClassifier.src.client.probeClassifier
