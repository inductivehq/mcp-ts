import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.Intent.Boundaries

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev describeError.requires (preState : describeError.Pre) : Prop :=
  preState.error.foreignCells

@[simp] abbrev describeError.ensures (_ : describeError.Post) : Prop := True

@[simp] abbrev describeError.throws (_ : describeError.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev describeError.spec : Prop :=
  ∀ discoverBoundary, Intent.DiscoverContract (GF := GF) discoverBoundary →
    describeError.triple (GF := GF) describeError.requires describeError.ensures describeError.throws

end

end McpProbeClassifier.src.client.probeClassifier
