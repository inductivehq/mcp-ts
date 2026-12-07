import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.Intent.Predicates

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyHttpError.requires (_ : classifyHttpError.Pre) : Prop := True

@[simp] abbrev classifyHttpError.ensures (postState : classifyHttpError.Post) : Prop :=
  (postState.old.outcome.status = 401 ∨ postState.old.outcome.status = 403 ∨ 500 ≤ postState.old.outcome.status) →
    Intent.IsErrorVerdict postState.ret

@[simp] abbrev classifyHttpError.throws (_ : classifyHttpError.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyHttpError.spec : Prop :=
  ∀ discoverBoundary, Intent.DiscoverContract (GF := GF) discoverBoundary →
    ∀ permission, classifyHttpError.triple (GF := GF) permission classifyHttpError.requires
      classifyHttpError.ensures classifyHttpError.throws

end

end McpProbeClassifier.src.client.probeClassifier
