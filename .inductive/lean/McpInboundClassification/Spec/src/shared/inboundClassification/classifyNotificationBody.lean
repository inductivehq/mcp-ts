import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.Intent.Boundaries
import McpInboundClassification.Spec.Intent.Predicates

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyNotificationBody.requires (preState : classifyNotificationBody.Pre) : Prop :=
  McpInboundClassification.Intent.UnknownNoForeign preState.body

@[simp] abbrev classifyNotificationBody.ensures (postState : classifyNotificationBody.Post) : Prop :=
  let request := postState.old.request
  let body := postState.old.body
  let params := body.get (utf16 "params")
  let outcome := postState.ret
  postState.request = request ∧
  (McpInboundClassification.Intent.HasClaim params →
    (∀ claimed, ¬ McpInboundClassification.Intent.ClaimedVersion params claimed) →
    McpInboundClassification.Intent.RejectsWith outcome 400 (-32602)) ∧
  (∀ method claimed,
    body.get (utf16 "method") = .string method →
    McpInboundClassification.Intent.ClaimedVersion params claimed →
    ((∃ v, request.protocolVersionHeader = some v ∧ v ≠ claimed) ∨
     (McpInboundClassification.Intent.IsModernProtocolVersion claimed ∧
      ∃ v, request.mcpMethodHeader = some v ∧ v ≠ method)) →
    McpInboundClassification.Intent.RejectsWith outcome 400 (-32020)) ∧
  (∀ method,
    body.get (utf16 "method") = .string method →
    ¬ McpInboundClassification.Intent.HasClaim params →
    (∃ v, request.protocolVersionHeader = some v ∧ McpInboundClassification.Intent.IsModernProtocolVersion v) →
    (∃ v, request.mcpMethodHeader = some v ∧ v ≠ method) →
    McpInboundClassification.Intent.RejectsWith outcome 400 (-32020))

@[simp] abbrev classifyNotificationBody.throws (_ : classifyNotificationBody.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyNotificationBody.spec : Prop :=
  ∀ boundary, McpInboundClassification.Intent.InboundContract (GF := GF) boundary →
    ∀ p, classifyNotificationBody.triple (GF := GF) p classifyNotificationBody.requires
      classifyNotificationBody.ensures classifyNotificationBody.throws

end

end McpInboundClassification.src.shared.inboundClassification
