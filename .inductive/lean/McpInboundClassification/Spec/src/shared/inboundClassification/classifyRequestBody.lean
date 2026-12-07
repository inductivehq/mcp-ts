import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyRequestBody.requires (_ : classifyRequestBody.Pre) : Prop := True

@[simp] abbrev classifyRequestBody.ensures (_ : classifyRequestBody.Post) : Prop := True

@[simp] abbrev classifyRequestBody.throws (_ : classifyRequestBody.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyRequestBody.spec : Prop :=
  ∀ p, classifyRequestBody.triple (GF := GF) p classifyRequestBody.requires classifyRequestBody.ensures
    classifyRequestBody.throws

end

end McpInboundClassification.src.shared.inboundClassification
