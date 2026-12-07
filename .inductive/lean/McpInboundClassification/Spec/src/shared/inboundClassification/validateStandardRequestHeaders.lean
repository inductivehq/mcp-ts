import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.Intent.Boundaries
import McpInboundClassification.Spec.Intent.Predicates

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev validateStandardRequestHeaders.requires (preState : validateStandardRequestHeaders.Pre) : Prop :=
  match preState.route with
  | .modern_request message _ => McpInboundClassification.Intent.UnknownNoForeign message
  | _ => True

@[simp] abbrev validateStandardRequestHeaders.ensures (boundary : McpInboundClassification.Intent.InboundBoundary)
    (postState : validateStandardRequestHeaders.Post) : Prop :=
  McpInboundClassification.Intent.standardHeaderRules boundary postState.old.request postState.old.route postState.ret

@[simp] abbrev validateStandardRequestHeaders.throws (_ : validateStandardRequestHeaders.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev validateStandardRequestHeaders.spec : Prop :=
  ∀ boundary, McpInboundClassification.Intent.InboundContract (GF := GF) boundary →
    ∀ p, validateStandardRequestHeaders.triple (GF := GF) p
      validateStandardRequestHeaders.requires (validateStandardRequestHeaders.ensures boundary) validateStandardRequestHeaders.throws

end

end McpInboundClassification.src.shared.inboundClassification
