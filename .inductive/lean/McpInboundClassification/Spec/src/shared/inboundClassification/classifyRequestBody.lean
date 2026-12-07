import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.Intent.Boundaries
import McpInboundClassification.Spec.Intent.Predicates

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyRequestBody.requires (preState : classifyRequestBody.Pre) : Prop :=
  McpInboundClassification.Intent.UnknownNoForeign preState.body

@[simp] abbrev classifyRequestBody.ensures (boundary : McpInboundClassification.Intent.InboundBoundary)
    (postState : classifyRequestBody.Post) : Prop :=
  let request := postState.old.request
  let body := postState.old.body
  let params := body.get (utf16 "params")
  let outcome := postState.ret
  postState.request = request ∧
  (body.get (utf16 "method") = .string (utf16 "initialize") →
    (∀ claimed, ¬ McpInboundClassification.Intent.ValidModernClaim boundary params claimed) →
      ((∃ v, request.protocolVersionHeader = some v ∧ McpInboundClassification.Intent.IsModernProtocolVersion v) →
        McpInboundClassification.Intent.RejectsWith outcome 400 (-32020)) ∧
      ((¬ ∃ v, request.protocolVersionHeader = some v ∧ McpInboundClassification.Intent.IsModernProtocolVersion v) →
        ∃ requestedVersion, outcome = .legacy (utf16 "initialize") requestedVersion)) ∧
  (body.get (utf16 "method") = .string (utf16 "initialize") →
    ∀ claimed, McpInboundClassification.Intent.ValidModernClaim boundary params claimed →
      (∀ reason requestedVersion, outcome ≠ .legacy reason requestedVersion) ∧
      (request.protocolVersionHeader = none → request.mcpMethodHeader = none →
        outcome = .modern_request body { era := utf16 "modern", revision := some claimed })) ∧
  (body.get (utf16 "method") ≠ .string (utf16 "initialize") →
    McpInboundClassification.Intent.HasClaim params →
    ∀ metaEntries, McpInboundClassification.Intent.MetaEntriesOf params metaEntries →
      boundary.envelopeIssues (.object metaEntries) ≠ [] →
      McpInboundClassification.Intent.RejectsWith outcome 400 (-32602)) ∧
  (body.get (utf16 "method") ≠ .string (utf16 "initialize") →
    ¬ McpInboundClassification.Intent.HasClaim params →
    (∃ v, request.protocolVersionHeader = some v ∧ McpInboundClassification.Intent.IsModernProtocolVersion v) →
    McpInboundClassification.Intent.RejectsWith outcome 400 (-32602)) ∧
  (∀ method claimed metaEntries,
    body.get (utf16 "method") = .string method →
    method ≠ utf16 "initialize" →
    McpInboundClassification.Intent.MetaEntriesOf params metaEntries →
    metaEntries.lookup McpInboundClassification.Intent.protocolVersionMetaKey = some (.string claimed) →
    boundary.envelopeIssues (.object metaEntries) = [] →
    ((∃ v, request.protocolVersionHeader = some v ∧ v ≠ claimed) ∨
     (∃ v, request.mcpMethodHeader = some v ∧ v ≠ method)) →
      McpInboundClassification.Intent.RejectsWith outcome 400 (-32020))

@[simp] abbrev classifyRequestBody.throws (_ : classifyRequestBody.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyRequestBody.spec : Prop :=
  ∀ boundary, McpInboundClassification.Intent.InboundContract (GF := GF) boundary →
    ∀ p, classifyRequestBody.triple (GF := GF) p classifyRequestBody.requires
      (classifyRequestBody.ensures boundary) classifyRequestBody.throws

end

end McpInboundClassification.src.shared.inboundClassification
