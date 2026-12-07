import McpInboundClassification.Spec.Intent.Boundaries
import McpInboundClassification.Spec.Intent.Predicates
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

/-! Specgen intent backing

[[backing]]
cardIds = ["01a24d84-0c02-70fa-bc40-73049c373ab9"] # inbound-non-post-and-envelope-precedence
theorem = "McpInboundClassification.«a non-POST request is legacy and an initialize request is legacy only without a valid modern envelope claim»"
module = "McpInboundClassification.Proof.Guarantees.InboundNonPostAndEnvelopePrecedence"
explanation = "A request whose upper-cased HTTP method is not POST is classified legacy with reason http-method. A POSTed initialize request without a valid modern envelope claim is legacy with reason initialize, or is rejected with HTTP 400 and -32020 when its protocol-version header names a modern revision. A POSTed initialize request whose params carry a modern claim that the modern codec accepts is never legacy, and with no protocol-version and Mcp-Method headers it is the modern request with the claimed revision. Assumes the trusted boundary InboundContract: ASCII case conversion, the JSON-RPC shape guards, the modern codec's envelope validation, and ProtocolError construction, and UnknownNoForeign on the JSON body."
proposition = "McpInboundClassification.Specgen.«a non-POST request is legacy and an initialize request is legacy only without a valid modern envelope claim»"
files = [{ path = ".inductive/lean/McpInboundClassification/Proof/Guarantees/InboundNonPostAndEnvelopePrecedence.lean", purpose = "Prove the claim from the generated code's specs." }]

[[backing]]
cardIds = ["01a24d84-0c02-70fb-9f7b-d7ad4dbd8b0f"] # inbound-header-body-cross-check-and-malformed-claim
theorem = "McpInboundClassification.«a failed envelope claim is rejected with -32602 and a header and body disagreement with -32020»"
module = "McpInboundClassification.Proof.Guarantees.InboundHeaderBodyCrossCheckAndMalformedClaim"
explanation = "A request whose present protocol-version claim fails envelope validation, a notification whose claim is not a protocol-version string, and an un-enveloped non-initialize request under a modern protocol-version header are rejected with HTTP 400 and -32602. A request or notification whose protocol-version header differs from its claimed version, or whose Mcp-Method header differs from the body method (for a notification, when the claim is modern or the header names a modern version), is rejected with HTTP 400 and -32020. Headers are compared after trimming tabs and spaces. Assumes the trusted boundary InboundContract and UnknownNoForeign on the JSON body."
proposition = "McpInboundClassification.Specgen.«a failed envelope claim is rejected with -32602 and a header and body disagreement with -32020»"
files = [{ path = ".inductive/lean/McpInboundClassification/Proof/Guarantees/InboundHeaderBodyCrossCheckAndMalformedClaim.lean", purpose = "Prove the claim from the generated code's specs." }]

[[backing]]
cardIds = ["01a24d84-0c02-70fc-bcbf-1bf9d3cb6b4f"] # inbound-standard-headers-and-modern-only-strict
theorem = "McpInboundClassification.«standard request headers are enforced with -32020 and a modern-only endpoint refuses legacy routes»"
module = "McpInboundClassification.Proof.Guarantees.InboundStandardHeadersAndModernOnlyStrict"
explanation = "validateStandardRequestHeaders never rejects a notification, and rejects a modern request with HTTP 400 and -32020 when the protocol-version header is missing, then when the Mcp-Method header is missing, then, for a method that mirrors a body field (tools/call, prompts/get, resources/read, tasks/get, tasks/update, tasks/cancel; any other method name, such as an inherited object property, mirrors none), when the Mcp-Name header is missing while the body has the field, does not decode, or disagrees with it. modernOnlyStrictRejection maps a non-POST route to 405, a batch or posted response to 400 and -32600, a legacy notification to undefined, and an initialize or no-claim route to 400 and -32022 with data that lists the supported versions and echoes requested only when it is defined. Assumes the trusted boundary InboundContract and UnknownNoForeign on the modern request message."
proposition = "McpInboundClassification.Specgen.«standard request headers are enforced with -32020 and a modern-only endpoint refuses legacy routes»"
files = [{ path = ".inductive/lean/McpInboundClassification/Proof/Guarantees/InboundStandardHeadersAndModernOnlyStrict.lean", purpose = "Prove the claim from the generated code's specs." }]
-/

def McpInboundClassification.Specgen.«a non-POST request is legacy and an initialize request is legacy only without a valid modern envelope claim» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpInboundClassification.Impls]
    (boundary : McpInboundClassification.Intent.InboundBoundary),
    McpInboundClassification.Intent.InboundContract (GF := GF) boundary →
    ∀ (permission : InductiveLean.TypeScript.Perm),
      McpInboundClassification.src.shared.inboundClassification.classifyInboundRequest.triple (GF := GF) permission
        (fun pre => McpInboundClassification.Intent.UnknownNoForeign pre.request.body)
        (fun post => McpInboundClassification.Intent.nonPostAndEnvelopePrecedence boundary post.old.request post.ret)
        (fun _ => False)
)

def McpInboundClassification.Specgen.«a failed envelope claim is rejected with -32602 and a header and body disagreement with -32020» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpInboundClassification.Impls]
    (boundary : McpInboundClassification.Intent.InboundBoundary),
    McpInboundClassification.Intent.InboundContract (GF := GF) boundary →
    ∀ (permission : InductiveLean.TypeScript.Perm),
      McpInboundClassification.src.shared.inboundClassification.classifyInboundRequest.triple (GF := GF) permission
        (fun pre => McpInboundClassification.Intent.UnknownNoForeign pre.request.body)
        (fun post => McpInboundClassification.Intent.envelopeAndHeaderRejections boundary post.old.request post.ret)
        (fun _ => False)
)

def McpInboundClassification.Specgen.«standard request headers are enforced with -32020 and a modern-only endpoint refuses legacy routes» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpInboundClassification.Impls]
    (boundary : McpInboundClassification.Intent.InboundBoundary),
    McpInboundClassification.Intent.InboundContract (GF := GF) boundary →
    ∀ (permission : InductiveLean.TypeScript.Perm),
      McpInboundClassification.src.shared.inboundClassification.validateStandardRequestHeaders.triple (GF := GF) permission
        (fun pre => match pre.route with | .modern_request message _ => McpInboundClassification.Intent.UnknownNoForeign message | _ => True)
        (fun post => McpInboundClassification.Intent.standardHeaderRules boundary post.old.request post.old.route post.ret)
        (fun _ => False) ∧
      McpInboundClassification.src.shared.inboundClassification.modernOnlyStrictRejection.triple (GF := GF) permission
        (fun _ => True)
        (fun post => McpInboundClassification.Intent.modernOnlyStrictRules post.old.route post.old.supportedVersions post.ret)
        (fun _ => False)
)
