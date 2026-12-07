import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev HEADER_MISMATCH_ERROR_CODE.requires (_ : HEADER_MISMATCH_ERROR_CODE.Pre) : Prop := True

@[simp] abbrev HEADER_MISMATCH_ERROR_CODE.ensures (_ : HEADER_MISMATCH_ERROR_CODE.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev HEADER_MISMATCH_ERROR_CODE.spec : Prop :=
  HEADER_MISMATCH_ERROR_CODE.triple (GF := GF) HEADER_MISMATCH_ERROR_CODE.requires HEADER_MISMATCH_ERROR_CODE.ensures

end

end McpInboundClassification.src.shared.inboundClassification
