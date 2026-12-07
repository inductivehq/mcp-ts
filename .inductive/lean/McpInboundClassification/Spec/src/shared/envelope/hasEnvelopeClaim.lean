import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs
import McpInboundClassification.Spec.Intent.Predicates

namespace McpInboundClassification.src.shared.envelope
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev hasEnvelopeClaim.requires (preState : hasEnvelopeClaim.Pre) : Prop :=
  McpInboundClassification.Intent.UnknownNoForeign preState.params

@[simp] abbrev hasEnvelopeClaim.ensures (postState : hasEnvelopeClaim.Post) : Prop :=
  postState.ret = true ↔ McpInboundClassification.Intent.HasClaim postState.old.params

@[simp] abbrev hasEnvelopeClaim.throws (_ : hasEnvelopeClaim.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev hasEnvelopeClaim.spec : Prop :=
  hasEnvelopeClaim.triple (GF := GF) hasEnvelopeClaim.requires hasEnvelopeClaim.ensures hasEnvelopeClaim.throws

end

end McpInboundClassification.src.shared.envelope
