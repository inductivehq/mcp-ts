import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyRpcError.requires (_ : classifyRpcError.Pre) : Prop := True

@[simp] abbrev classifyRpcError.ensures (_ : classifyRpcError.Post) : Prop := True

@[simp] abbrev classifyRpcError.throws (_ : classifyRpcError.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyRpcError.spec : Prop :=
  ∀ p, classifyRpcError.triple (GF := GF) p classifyRpcError.requires classifyRpcError.ensures
    classifyRpcError.throws

end

end McpProbeClassifier.src.client.probeClassifier
