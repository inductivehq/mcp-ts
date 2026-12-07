import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.crossCheckMismatch
import McpInboundClassification.Spec.src.shared.inboundClassification.rejection
import McpInboundClassification.Triple.src.types.errors.ProtocolError.Triples.Defs
import McpInboundClassification.Spec.src.types.errors.ProtocolError.new
import McpInboundClassification.Spec.src.shared.inboundClassification.HEADER_MISMATCH_ERROR_CODE

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem crossCheckMismatch.wp_proof (wp_rejection : rejection.spec (GF := GF))
    (h_new : src.types.errors.ProtocolError.new.spec (GF := GF))
    (wp_HEADER_MISMATCH_ERROR_CODE : HEADER_MISMATCH_ERROR_CODE.spec (GF := GF)) :
    crossCheckMismatch.spec (GF := GF) := by
  sorry

end

end McpInboundClassification.src.shared.inboundClassification
