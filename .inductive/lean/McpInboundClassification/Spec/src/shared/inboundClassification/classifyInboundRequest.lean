import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyInboundRequest.requires (_ : classifyInboundRequest.Pre) : Prop := True

@[simp] abbrev classifyInboundRequest.ensures (_ : classifyInboundRequest.Post) : Prop := True

@[simp] abbrev classifyInboundRequest.throws (_ : classifyInboundRequest.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyInboundRequest.spec : Prop :=
  ∀ p, classifyInboundRequest.triple (GF := GF) p classifyInboundRequest.requires classifyInboundRequest.ensures
    classifyInboundRequest.throws

end

end McpInboundClassification.src.shared.inboundClassification
