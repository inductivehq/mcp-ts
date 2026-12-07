import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.Intent.Predicates

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyRpcError.requires (preState : classifyRpcError.Pre) : Prop :=
  Intent.UnknownNoForeign preState.outcome.data ∧ preState.outcome.data.isArray = false

@[simp] abbrev classifyRpcError.ensures (postState : classifyRpcError.Post) : Prop :=
  postState.old.outcome.code = -32022 → ∀ supported, Intent.ListsSupportedVersions postState.old.outcome.data supported →
    (∀ version, Intent.FirstShared postState.old.context.clientModernVersions
      (fun candidate => candidate ∈ supported ∧ Intent.IsModernProtocolVersion candidate) version →
      ∃ error, postState.ret = .corrective version error) ∧
    ((∃ modernVersion, modernVersion ∈ supported ∧ Intent.IsModernProtocolVersion modernVersion) →
      (∀ version ∈ postState.old.context.clientModernVersions,
        version ∈ supported → ¬ Intent.IsModernProtocolVersion version) →
      Intent.IsErrorVerdict postState.ret)

@[simp] abbrev classifyRpcError.throws (_ : classifyRpcError.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyRpcError.spec : Prop :=
  ∀ discoverBoundary, Intent.DiscoverContract (GF := GF) discoverBoundary →
    ∀ permission, classifyRpcError.triple (GF := GF) permission classifyRpcError.requires
      classifyRpcError.ensures classifyRpcError.throws

end

end McpProbeClassifier.src.client.probeClassifier
