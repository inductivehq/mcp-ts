import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyBatch.requires (_ : classifyBatch.Pre) : Prop := True

@[simp] abbrev classifyBatch.ensures (_ : classifyBatch.Post) : Prop := True

@[simp] abbrev classifyBatch.throws (_ : classifyBatch.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyBatch.spec : Prop :=
  ∀ p, classifyBatch.triple (GF := GF) p classifyBatch.requires classifyBatch.ensures
    classifyBatch.throws

end

end McpInboundClassification.src.shared.inboundClassification
