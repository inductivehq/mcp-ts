import McpInboundClassification.Specgen
import McpInboundClassification.Link
import McpInboundClassification.Proof.src.shared.envelope.validateEnvelopeMeta
import McpInboundClassification.Proof.src.shared.inboundClassification.classifyRequestBody
import McpInboundClassification.Proof.src.shared.inboundClassification.classifyNotificationBody
import McpInboundClassification.Proof.src.shared.inboundClassification.classifyInboundRequest

namespace McpInboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «a non-POST request is legacy and an initialize request is legacy only without a valid modern envelope claim» :
    McpInboundClassification.Specgen.«a non-POST request is legacy and an initialize request is legacy only without a valid modern envelope claim» := by
  intro hlc GF _ _ boundary hContract permission request request₀
  have hTriple := src.shared.inboundClassification.classifyInboundRequest.wp_core (GF := GF)
    src.shared.inboundClassification.stripHttpOws.wp
    src.shared.inboundClassification.isPlainObject.wp
    (src.shared.inboundClassification.classifyRequestBody.wp_core
      src.shared.protocolEras.isModernProtocolVersion.wp
      src.shared.inboundClassification.isPlainObject.wp
      src.shared.envelope.hasEnvelopeClaim.wp
      src.shared.envelope.requestMetaOf.wp
      src.shared.envelope.envelopeClaimVersion.wp
      src.shared.inboundClassification.classificationForClaim.wp)
    (src.shared.inboundClassification.classifyNotificationBody.wp_core
      src.shared.protocolEras.isModernProtocolVersion.wp
      src.shared.envelope.hasEnvelopeClaim.wp
      src.shared.envelope.envelopeClaimVersion.wp
      src.shared.envelope.requestMetaOf.wp
      src.shared.envelope.validateEnvelopeMeta.wp_core
      core.constants.PROTOCOL_VERSION_META_KEY.wp
      src.shared.inboundClassification.classificationForClaim.wp)
    boundary hContract permission request request₀
  iintro %post ⟨Hreq, %hReq⟩ Hpost
  wp_apply hTriple $$ [Hreq] with %res Hres
  · isplitl [Hreq]
    · iexact Hreq
    · ipureintro; exact hReq
  iapply Hpost
  icases Hres with (⟨%req1, %ret1, %retM1, %hRes, Hreq1, Hout1, %hEns⟩ |
    ⟨%req1, %thrown, %hRes, Hreq1, %hThrows⟩)
  · ileft
    iexists req1, ret1, retM1
    iframe Hreq1 Hout1
    ipureintro
    exact ⟨hRes, hEns.1⟩
  · exact False.elim hThrows

end McpInboundClassification
