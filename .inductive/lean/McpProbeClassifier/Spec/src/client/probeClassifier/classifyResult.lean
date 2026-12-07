import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.Intent.Predicates

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyResult.requires (_ : classifyResult.Pre) : Prop := True

@[simp] abbrev classifyResult.ensures (discoverBoundary : Intent.DiscoverBoundary)
    (postState : classifyResult.Post) : Prop :=
  ∀ discover, discoverBoundary.discoverResult postState.old.result = some discover →
    ∀ version, Intent.FirstShared postState.old.context.clientModernVersions
      (fun candidate => candidate ∈ discover.supportedVersions) version →
      postState.ret = .modern version discover

@[simp] abbrev classifyResult.throws (_ : classifyResult.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyResult.spec : Prop :=
  ∀ discoverBoundary, Intent.DiscoverContract (GF := GF) discoverBoundary →
    ∀ permission, classifyResult.triple (GF := GF) permission classifyResult.requires
      (classifyResult.ensures discoverBoundary) classifyResult.throws

end

end McpProbeClassifier.src.client.probeClassifier
