import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.Intent.Predicates

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classificationForClaim.requires (_ : classificationForClaim.Pre) : Prop := True

@[simp] abbrev classificationForClaim.ensures (postState : classificationForClaim.Post) : Prop :=
  (postState.old.claimedVersion = none →
    postState.ret = { era := utf16 "modern", revision := none }) ∧
  (∀ claimed, postState.old.claimedVersion = some claimed →
    (McpInboundClassification.Intent.IsModernProtocolVersion claimed →
      postState.ret = { era := utf16 "modern", revision := some claimed }) ∧
    (¬ McpInboundClassification.Intent.IsModernProtocolVersion claimed →
      postState.ret = { era := utf16 "legacy", revision := some claimed }))

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev classificationForClaim.spec : Prop :=
  ∀ p, classificationForClaim.triple (GF := GF) p classificationForClaim.requires classificationForClaim.ensures

end

end McpInboundClassification.src.shared.inboundClassification
