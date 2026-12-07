import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.Intent.Predicates

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyProbeOutcome.requires (preState : classifyProbeOutcome.Pre) : Prop :=
  Intent.OutcomeCarriedValuesUsable preState.outcome

@[simp] abbrev classifyProbeOutcome.ensures (discoverBoundary : Intent.DiscoverBoundary)
    (postState : classifyProbeOutcome.Post) : Prop :=
  Intent.probeVerdictRules discoverBoundary postState.old.outcome postState.old.context postState.ret

@[simp] abbrev classifyProbeOutcome.throws (_ : classifyProbeOutcome.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyProbeOutcome.spec : Prop :=
  ∀ discoverBoundary, Intent.DiscoverContract (GF := GF) discoverBoundary →
    ∀ permission, classifyProbeOutcome.triple (GF := GF) permission classifyProbeOutcome.requires
      (classifyProbeOutcome.ensures discoverBoundary) classifyProbeOutcome.throws

end

end McpProbeClassifier.src.client.probeClassifier
