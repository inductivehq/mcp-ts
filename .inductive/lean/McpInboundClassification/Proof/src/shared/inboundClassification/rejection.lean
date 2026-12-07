import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.rejection
import McpInboundClassification.Triple.src.types.errors.ProtocolError.Triples.Defs
import McpInboundClassification.Spec.src.types.errors.ProtocolError.code
import McpInboundClassification.Spec.src.types.errors.ProtocolError.message
import McpInboundClassification.Spec.src.types.errors.ProtocolError.data

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem rejection.wp_proof (h_code : src.types.errors.ProtocolError.code.spec (GF := GF))
    (h_message : src.types.errors.ProtocolError.message.spec (GF := GF))
    (h_data : src.types.errors.ProtocolError.data.spec (GF := GF)) :
    rejection.spec (GF := GF) := by
  sorry

end

end McpInboundClassification.src.shared.inboundClassification
