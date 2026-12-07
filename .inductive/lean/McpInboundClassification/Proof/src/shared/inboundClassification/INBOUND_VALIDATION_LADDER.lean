import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.INBOUND_VALIDATION_LADDER
import McpInboundClassification.Spec.src.shared.inboundClassification.HEADER_MISMATCH_ERROR_CODE

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem INBOUND_VALIDATION_LADDER.wp_proof
    (wp_HEADER_MISMATCH_ERROR_CODE : HEADER_MISMATCH_ERROR_CODE.spec (GF := GF)) :
    INBOUND_VALIDATION_LADDER.spec (GF := GF) := by
  sorry

end

end McpInboundClassification.src.shared.inboundClassification
