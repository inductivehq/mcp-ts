import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev describeError.requires (_ : describeError.Pre) : Prop := True

@[simp] abbrev describeError.ensures (_ : describeError.Post) : Prop := True

@[simp] abbrev describeError.throws (_ : describeError.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev describeError.spec : Prop :=
  describeError.triple (GF := GF) describeError.requires describeError.ensures describeError.throws

end

end McpProbeClassifier.src.client.probeClassifier
