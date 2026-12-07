import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev MCP_NAME_HEADER_SOURCE.requires (_ : MCP_NAME_HEADER_SOURCE.Pre) : Prop := True

@[simp] abbrev MCP_NAME_HEADER_SOURCE.ensures (_ : MCP_NAME_HEADER_SOURCE.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev MCP_NAME_HEADER_SOURCE.spec : Prop :=
  MCP_NAME_HEADER_SOURCE.triple (GF := GF) MCP_NAME_HEADER_SOURCE.requires MCP_NAME_HEADER_SOURCE.ensures

end

end McpInboundClassification.src.shared.inboundClassification
