import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyResult.requires (_ : classifyResult.Pre) : Prop := True

@[simp] abbrev classifyResult.ensures (_ : classifyResult.Post) : Prop := True

@[simp] abbrev classifyResult.throws (_ : classifyResult.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyResult.spec : Prop :=
  ∀ p, classifyResult.triple (GF := GF) p classifyResult.requires classifyResult.ensures
    classifyResult.throws

end

end McpProbeClassifier.src.client.probeClassifier
