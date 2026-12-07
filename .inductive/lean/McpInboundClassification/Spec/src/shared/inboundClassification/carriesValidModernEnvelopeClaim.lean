import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.Intent.Predicates

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev carriesValidModernEnvelopeClaim.requires (preState : carriesValidModernEnvelopeClaim.Pre) : Prop :=
  McpInboundClassification.Intent.UnknownNoForeign preState.params

@[simp] abbrev carriesValidModernEnvelopeClaim.ensures (boundary : McpInboundClassification.Intent.InboundBoundary)
    (postState : carriesValidModernEnvelopeClaim.Post) : Prop :=
  postState.ret = true ↔ ∃ claimed, McpInboundClassification.Intent.ValidModernClaim boundary postState.old.params claimed

@[simp] abbrev carriesValidModernEnvelopeClaim.throws (_ : carriesValidModernEnvelopeClaim.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev carriesValidModernEnvelopeClaim.spec : Prop :=
  ∀ boundary, McpInboundClassification.Intent.InboundContract (GF := GF) boundary →
    carriesValidModernEnvelopeClaim.triple (GF := GF) carriesValidModernEnvelopeClaim.requires
      (carriesValidModernEnvelopeClaim.ensures boundary) carriesValidModernEnvelopeClaim.throws

end

end McpInboundClassification.src.shared.inboundClassification
