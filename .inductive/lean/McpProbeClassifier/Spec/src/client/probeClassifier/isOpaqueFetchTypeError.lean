import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.Intent.Boundaries

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev isOpaqueFetchTypeError.requires (preState : isOpaqueFetchTypeError.Pre) : Prop :=
  preState.error.foreignCells

@[simp] abbrev isOpaqueFetchTypeError.ensures (discoverBoundary : Intent.DiscoverBoundary)
    (postState : isOpaqueFetchTypeError.Post) : Prop :=
  ∀ inner, postState.old.error = .foreign inner → discoverBoundary.isPlainError inner → postState.ret = false

@[simp] abbrev isOpaqueFetchTypeError.throws (_ : isOpaqueFetchTypeError.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev isOpaqueFetchTypeError.spec : Prop :=
  ∀ discoverBoundary, Intent.DiscoverContract (GF := GF) discoverBoundary →
    isOpaqueFetchTypeError.triple (GF := GF) isOpaqueFetchTypeError.requires
      (isOpaqueFetchTypeError.ensures discoverBoundary) isOpaqueFetchTypeError.throws

end

end McpProbeClassifier.src.client.probeClassifier
