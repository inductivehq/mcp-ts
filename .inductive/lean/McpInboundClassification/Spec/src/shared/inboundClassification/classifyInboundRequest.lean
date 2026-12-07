import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.Intent.Boundaries
import McpInboundClassification.Spec.Intent.Predicates

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyInboundRequest.requires (preState : classifyInboundRequest.Pre) : Prop :=
  McpInboundClassification.Intent.UnknownNoForeign preState.request.body

@[simp] abbrev classifyInboundRequest.ensures
    (boundary : McpInboundClassification.Intent.InboundBoundary)
    (postState : classifyInboundRequest.Post) : Prop :=
  McpInboundClassification.Intent.nonPostAndEnvelopePrecedence boundary postState.old.request postState.ret ∧
  McpInboundClassification.Intent.envelopeAndHeaderRejections boundary postState.old.request postState.ret

@[simp] abbrev classifyInboundRequest.throws (_ : classifyInboundRequest.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyInboundRequest.spec : Prop :=
  ∀ boundary, McpInboundClassification.Intent.InboundContract (GF := GF) boundary →
    ∀ p, classifyInboundRequest.triple (GF := GF) p classifyInboundRequest.requires
      (classifyInboundRequest.ensures boundary) classifyInboundRequest.throws

end

end McpInboundClassification.src.shared.inboundClassification
