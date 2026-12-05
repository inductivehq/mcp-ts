import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Models.ProtocolEraOrder

namespace McpProtocolEras.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev legacyProtocolVersions.requires (_ : legacyProtocolVersions.Pre) : Prop := True

@[simp] abbrev legacyProtocolVersions.ensures (result : legacyProtocolVersions.Post) : Prop :=
  result.ret = result.old.versions.filter (fun version => decide (version < McpProtocolEras.Models.firstModernProtocolVersion))

@[simp] abbrev legacyProtocolVersions.throws (_ : legacyProtocolVersions.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev legacyProtocolVersions.spec : Prop :=
  ∀ p, legacyProtocolVersions.triple (GF := GF) p legacyProtocolVersions.requires legacyProtocolVersions.ensures
    legacyProtocolVersions.throws

end

end McpProtocolEras.src.shared.protocolEras
