import McpInboundClassification.Triple.core.constants.Triples.Defs

namespace McpInboundClassification.core.constants
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev PROTOCOL_VERSION_META_KEY.requires (_ : PROTOCOL_VERSION_META_KEY.Pre) : Prop := True

@[simp] abbrev PROTOCOL_VERSION_META_KEY.ensures (_ : PROTOCOL_VERSION_META_KEY.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev PROTOCOL_VERSION_META_KEY.spec : Prop :=
  PROTOCOL_VERSION_META_KEY.triple (GF := GF) PROTOCOL_VERSION_META_KEY.requires PROTOCOL_VERSION_META_KEY.ensures

end

end McpInboundClassification.core.constants
