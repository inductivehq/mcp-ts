import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.modernOnlyStrictRejection
import McpInboundClassification.Spec.src.shared.inboundClassification.rejection
import McpInboundClassification.Triple.src.types.errors.ProtocolError.Triples.Defs
import McpInboundClassification.Spec.src.types.errors.ProtocolError.new
import McpInboundClassification.Triple.src.types.errors.UnsupportedProtocolVersionError.Triples.Defs
import McpInboundClassification.Spec.src.types.errors.UnsupportedProtocolVersionError.new

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem modernOnlyStrictRejection.wp_proof (wp_rejection : rejection.spec (GF := GF))
    (h_ProtocolError_new : src.types.errors.ProtocolError.new.spec (GF := GF))
    (h_UnsupportedProtocolVersionError_new : src.types.errors.UnsupportedProtocolVersionError.new.spec (GF := GF)) :
    modernOnlyStrictRejection.spec (GF := GF) := by
  sorry

end

end McpInboundClassification.src.shared.inboundClassification
