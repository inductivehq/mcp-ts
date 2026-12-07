import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyProbeOutcome.requires (_ : classifyProbeOutcome.Pre) : Prop := True

@[simp] abbrev classifyProbeOutcome.ensures (_ : classifyProbeOutcome.Post) : Prop := True

@[simp] abbrev classifyProbeOutcome.throws (_ : classifyProbeOutcome.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyProbeOutcome.spec : Prop :=
  ∀ p, classifyProbeOutcome.triple (GF := GF) p classifyProbeOutcome.requires classifyProbeOutcome.ensures
    classifyProbeOutcome.throws

end

end McpProbeClassifier.src.client.probeClassifier
