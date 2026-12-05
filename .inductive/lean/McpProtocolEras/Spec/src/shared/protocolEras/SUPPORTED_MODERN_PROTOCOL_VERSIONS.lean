import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs

namespace McpProtocolEras.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev SUPPORTED_MODERN_PROTOCOL_VERSIONS.requires (_ : SUPPORTED_MODERN_PROTOCOL_VERSIONS.Pre) : Prop := True

@[simp] abbrev SUPPORTED_MODERN_PROTOCOL_VERSIONS.ensures (_ : SUPPORTED_MODERN_PROTOCOL_VERSIONS.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev SUPPORTED_MODERN_PROTOCOL_VERSIONS.spec : Prop :=
  SUPPORTED_MODERN_PROTOCOL_VERSIONS.triple (GF := GF) SUPPORTED_MODERN_PROTOCOL_VERSIONS.requires SUPPORTED_MODERN_PROTOCOL_VERSIONS.ensures

end

end McpProtocolEras.src.shared.protocolEras
