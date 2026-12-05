import McpProtocolEras.TypeLemmas
import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Spec.src.shared.protocolEras.SUPPORTED_MODERN_PROTOCOL_VERSIONS
import McpProtocolEras.Spec.src.shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION

namespace McpProtocolEras.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem SUPPORTED_MODERN_PROTOCOL_VERSIONS.wp_proof
    (wp_FIRST_MODERN_PROTOCOL_VERSION : FIRST_MODERN_PROTOCOL_VERSION.spec (GF := GF)) :
    SUPPORTED_MODERN_PROTOCOL_VERSIONS.spec (GF := GF) := by
  sorry

end

end McpProtocolEras.src.shared.protocolEras
