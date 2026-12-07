import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs
import McpInboundClassification.Spec.Intent.Predicates

namespace McpInboundClassification.src.shared.envelope
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev envelopeClaimVersion.requires (preState : envelopeClaimVersion.Pre) : Prop :=
  McpInboundClassification.Intent.UnknownNoForeign preState.params

@[simp] abbrev envelopeClaimVersion.ensures (postState : envelopeClaimVersion.Post) : Prop :=
  ∀ claimed, postState.ret = some claimed ↔ McpInboundClassification.Intent.ClaimedVersion postState.old.params claimed

@[simp] abbrev envelopeClaimVersion.throws (_ : envelopeClaimVersion.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev envelopeClaimVersion.spec : Prop :=
  envelopeClaimVersion.triple (GF := GF) envelopeClaimVersion.requires envelopeClaimVersion.ensures
    envelopeClaimVersion.throws

end

end McpInboundClassification.src.shared.envelope
