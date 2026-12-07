import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.carriesValidModernEnvelopeClaim
import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs
import McpInboundClassification.Spec.src.shared.envelope.hasEnvelopeClaim
import McpInboundClassification.Spec.src.shared.envelope.envelopeClaimVersion
import McpInboundClassification.Triple.src.shared.protocolEras.Triples.Defs
import McpInboundClassification.Spec.src.shared.protocolEras.isModernProtocolVersion
import McpInboundClassification.Spec.src.shared.envelope.requestMetaOf
import McpInboundClassification.Spec.src.shared.envelope.validateEnvelopeMeta

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem carriesValidModernEnvelopeClaim.wp_proof
    (wp_hasEnvelopeClaim : src.shared.envelope.hasEnvelopeClaim.spec (GF := GF))
    (wp_envelopeClaimVersion : src.shared.envelope.envelopeClaimVersion.spec (GF := GF))
    (wp_isModernProtocolVersion : src.shared.protocolEras.isModernProtocolVersion.spec (GF := GF))
    (wp_requestMetaOf : src.shared.envelope.requestMetaOf.spec (GF := GF))
    (wp_validateEnvelopeMeta : src.shared.envelope.validateEnvelopeMeta.spec (GF := GF)) :
    carriesValidModernEnvelopeClaim.spec (GF := GF) := by
  sorry

end

end McpInboundClassification.src.shared.inboundClassification
