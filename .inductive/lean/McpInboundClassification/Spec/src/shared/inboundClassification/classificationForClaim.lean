import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classificationForClaim.requires (_ : classificationForClaim.Pre) : Prop := True

@[simp] abbrev classificationForClaim.ensures (_ : classificationForClaim.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev classificationForClaim.spec : Prop :=
  ∀ p, classificationForClaim.triple (GF := GF) p classificationForClaim.requires classificationForClaim.ensures

end

end McpInboundClassification.src.shared.inboundClassification
