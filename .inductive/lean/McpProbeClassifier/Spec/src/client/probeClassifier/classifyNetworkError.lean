import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyNetworkError.requires (_ : classifyNetworkError.Pre) : Prop := True

@[simp] abbrev classifyNetworkError.ensures (_ : classifyNetworkError.Post) : Prop := True

@[simp] abbrev classifyNetworkError.throws (_ : classifyNetworkError.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyNetworkError.spec : Prop :=
  ∀ p, classifyNetworkError.triple (GF := GF) p classifyNetworkError.requires classifyNetworkError.ensures
    classifyNetworkError.throws

end

end McpProbeClassifier.src.client.probeClassifier
