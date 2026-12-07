import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev INBOUND_VALIDATION_LADDER.requires (_ : INBOUND_VALIDATION_LADDER.Pre) : Prop := True

@[simp] abbrev INBOUND_VALIDATION_LADDER.ensures (_ : INBOUND_VALIDATION_LADDER.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev INBOUND_VALIDATION_LADDER.spec : Prop :=
  INBOUND_VALIDATION_LADDER.triple (GF := GF) INBOUND_VALIDATION_LADDER.requires INBOUND_VALIDATION_LADDER.ensures

end

end McpInboundClassification.src.shared.inboundClassification
