import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.Intent.Boundaries

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev parseJsonRpcErrorBody.requires (_ : parseJsonRpcErrorBody.Pre) : Prop := True

@[simp] abbrev parseJsonRpcErrorBody.ensures (postState : parseJsonRpcErrorBody.Post) : Prop :=
  ∀ outcome, postState.ret = some outcome →
    Intent.UnknownNoForeign outcome.data ∧ outcome.data.isArray = false

@[simp] abbrev parseJsonRpcErrorBody.throws (_ : parseJsonRpcErrorBody.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev parseJsonRpcErrorBody.spec : Prop :=
  ∀ discoverBoundary, Intent.DiscoverContract (GF := GF) discoverBoundary →
    ∀ permission, parseJsonRpcErrorBody.triple (GF := GF) permission parseJsonRpcErrorBody.requires
      parseJsonRpcErrorBody.ensures parseJsonRpcErrorBody.throws

end

end McpProbeClassifier.src.client.probeClassifier
