import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev LADDER_ERROR_HTTP_STATUS.requires (_ : LADDER_ERROR_HTTP_STATUS.Pre) : Prop := True

@[simp] abbrev LADDER_ERROR_HTTP_STATUS.ensures (_ : LADDER_ERROR_HTTP_STATUS.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev LADDER_ERROR_HTTP_STATUS.spec : Prop :=
  LADDER_ERROR_HTTP_STATUS.triple (GF := GF) LADDER_ERROR_HTTP_STATUS.requires LADDER_ERROR_HTTP_STATUS.ensures

end

end McpInboundClassification.src.shared.inboundClassification
