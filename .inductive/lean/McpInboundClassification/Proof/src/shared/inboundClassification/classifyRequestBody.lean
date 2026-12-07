import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.classifyRequestBody
import McpInboundClassification.Triple.src.shared.protocolEras.Triples.Defs
import McpInboundClassification.Spec.src.shared.protocolEras.isModernProtocolVersion
import McpInboundClassification.Spec.src.shared.inboundClassification.carriesValidModernEnvelopeClaim
import McpInboundClassification.Spec.src.shared.inboundClassification.crossCheckMismatch
import McpInboundClassification.Spec.src.shared.inboundClassification.isPlainObject
import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs
import McpInboundClassification.Spec.src.shared.envelope.hasEnvelopeClaim
import McpInboundClassification.Spec.src.shared.envelope.requestMetaOf
import McpInboundClassification.Spec.src.shared.envelope.validateEnvelopeMeta
import McpInboundClassification.Spec.src.shared.inboundClassification.rejection
import McpInboundClassification.Triple.src.types.errors.ProtocolError.Triples.Defs
import McpInboundClassification.Spec.src.types.errors.ProtocolError.new
import McpInboundClassification.Spec.src.shared.envelope.envelopeClaimVersion
import McpInboundClassification.Spec.src.shared.inboundClassification.classificationForClaim
import McpInboundClassification.Triple.core.constants.Triples.Defs
import McpInboundClassification.Spec.core.constants.PROTOCOL_VERSION_META_KEY

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem classifyRequestBody.wp_proof
    (wp_isModernProtocolVersion : src.shared.protocolEras.isModernProtocolVersion.spec (GF := GF))
    (wp_carriesValidModernEnvelopeClaim : carriesValidModernEnvelopeClaim.spec (GF := GF))
    (wp_crossCheckMismatch : crossCheckMismatch.spec (GF := GF))
    (wp_isPlainObject : isPlainObject.spec (GF := GF))
    (wp_hasEnvelopeClaim : src.shared.envelope.hasEnvelopeClaim.spec (GF := GF))
    (wp_requestMetaOf : src.shared.envelope.requestMetaOf.spec (GF := GF))
    (wp_validateEnvelopeMeta : src.shared.envelope.validateEnvelopeMeta.spec (GF := GF))
    (wp_rejection : rejection.spec (GF := GF))
    (h_new : src.types.errors.ProtocolError.new.spec (GF := GF))
    (wp_envelopeClaimVersion : src.shared.envelope.envelopeClaimVersion.spec (GF := GF))
    (wp_classificationForClaim : classificationForClaim.spec (GF := GF))
    (wp_PROTOCOL_VERSION_META_KEY : core.constants.PROTOCOL_VERSION_META_KEY.spec (GF := GF)) :
    classifyRequestBody.spec (GF := GF) := by
  sorry

end

end McpInboundClassification.src.shared.inboundClassification
