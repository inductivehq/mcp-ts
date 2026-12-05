import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Models.ProtocolEraOrder

namespace McpProtocolEras.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev isModernProtocolVersion.requires (_ : isModernProtocolVersion.Pre) : Prop := True

@[simp] abbrev isModernProtocolVersion.ensures (result : isModernProtocolVersion.Post) : Prop :=
  result.ret = true ↔ McpProtocolEras.Models.isModernVersion result.old.version

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev isModernProtocolVersion.spec : Prop :=
  isModernProtocolVersion.triple (GF := GF) isModernProtocolVersion.requires isModernProtocolVersion.ensures

end

end McpProtocolEras.src.shared.protocolEras
