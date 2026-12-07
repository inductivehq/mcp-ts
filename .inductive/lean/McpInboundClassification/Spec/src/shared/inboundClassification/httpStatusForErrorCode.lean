import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev httpStatusForErrorCode.requires (_ : httpStatusForErrorCode.Pre) : Prop := True

@[simp] abbrev httpStatusForErrorCode.ensures (_ : httpStatusForErrorCode.Post) : Prop := True

@[simp] abbrev httpStatusForErrorCode.throws (_ : httpStatusForErrorCode.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev httpStatusForErrorCode.spec : Prop :=
  httpStatusForErrorCode.triple (GF := GF) httpStatusForErrorCode.requires httpStatusForErrorCode.ensures
    httpStatusForErrorCode.throws

end

end McpInboundClassification.src.shared.inboundClassification
