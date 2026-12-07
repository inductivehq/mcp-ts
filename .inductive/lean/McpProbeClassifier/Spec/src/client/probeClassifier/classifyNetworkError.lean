import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.Intent.Predicates

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyNetworkError.requires (preState : classifyNetworkError.Pre) : Prop :=
  preState.error.foreignCells

@[simp] abbrev classifyNetworkError.ensures (discoverBoundary : Intent.DiscoverBoundary)
    (postState : classifyNetworkError.Post) : Prop :=
  (postState.old.context.environment = utf16 "node" → Intent.IsErrorVerdict postState.ret) ∧
  (∀ inner, postState.old.error = .foreign inner → discoverBoundary.isPlainError inner →
    Intent.IsErrorVerdict postState.ret)

@[simp] abbrev classifyNetworkError.throws (_ : classifyNetworkError.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyNetworkError.spec : Prop :=
  ∀ discoverBoundary, Intent.DiscoverContract (GF := GF) discoverBoundary →
    ∀ permission, classifyNetworkError.triple (GF := GF) permission classifyNetworkError.requires
      (classifyNetworkError.ensures discoverBoundary) classifyNetworkError.throws

end

end McpProbeClassifier.src.client.probeClassifier
