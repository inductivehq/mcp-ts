import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.Intent.Predicates

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev parseSupportedList.requires (preState : parseSupportedList.Pre) : Prop :=
  Intent.UnknownNoForeign preState.data ∧ preState.data.isArray = false

@[simp] abbrev parseSupportedList.ensures (postState : parseSupportedList.Post) : Prop :=
  ∀ versions, postState.ret = some versions ↔ Intent.ListsSupportedVersions postState.old.data versions

@[simp] abbrev parseSupportedList.throws (_ : parseSupportedList.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev parseSupportedList.spec : Prop :=
  ∀ permission, parseSupportedList.triple (GF := GF) permission parseSupportedList.requires
    parseSupportedList.ensures parseSupportedList.throws

end

end McpProbeClassifier.src.client.probeClassifier
