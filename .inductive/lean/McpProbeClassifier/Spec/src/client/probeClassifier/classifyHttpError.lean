import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyHttpError.requires (_ : classifyHttpError.Pre) : Prop := True

@[simp] abbrev classifyHttpError.ensures (_ : classifyHttpError.Post) : Prop := True

@[simp] abbrev classifyHttpError.throws (_ : classifyHttpError.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyHttpError.spec : Prop :=
  ∀ p, classifyHttpError.triple (GF := GF) p classifyHttpError.requires classifyHttpError.ensures
    classifyHttpError.throws

end

end McpProbeClassifier.src.client.probeClassifier
