import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Models.ProtocolEraOrder

namespace McpProtocolEras.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev modernProtocolVersions.requires (_ : modernProtocolVersions.Pre) : Prop := True

@[simp] abbrev modernProtocolVersions.ensures (result : modernProtocolVersions.Post) : Prop :=
  result.ret = result.old.versions.filter (fun version => decide (¬ version < McpProtocolEras.Models.firstModernProtocolVersion))

@[simp] abbrev modernProtocolVersions.throws (_ : modernProtocolVersions.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev modernProtocolVersions.spec : Prop :=
  ∀ p, modernProtocolVersions.triple (GF := GF) p modernProtocolVersions.requires modernProtocolVersions.ensures
    modernProtocolVersions.throws

end

end McpProtocolEras.src.shared.protocolEras
