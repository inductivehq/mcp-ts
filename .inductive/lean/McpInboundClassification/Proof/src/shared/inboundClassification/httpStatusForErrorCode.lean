import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.httpStatusForErrorCode
import McpInboundClassification.Spec.src.shared.inboundClassification.LADDER_ERROR_HTTP_STATUS

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem httpStatusForErrorCode.wp_proof
    (wp_LADDER_ERROR_HTTP_STATUS : LADDER_ERROR_HTTP_STATUS.spec (GF := GF)) :
    httpStatusForErrorCode.spec (GF := GF) := by
  sorry

end

end McpInboundClassification.src.shared.inboundClassification
