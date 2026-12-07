import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.mcpNameSource
import McpInboundClassification.Spec.src.shared.inboundClassification.MCP_NAME_HEADER_SOURCE
import McpInboundClassification.Spec.src.shared.inboundClassification.isPlainObject

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem mcpNameSource.wp_proof (wp_MCP_NAME_HEADER_SOURCE : MCP_NAME_HEADER_SOURCE.spec (GF := GF))
    (wp_isPlainObject : isPlainObject.spec (GF := GF)) :
    mcpNameSource.spec (GF := GF) := by
  sorry

end

end McpInboundClassification.src.shared.inboundClassification
