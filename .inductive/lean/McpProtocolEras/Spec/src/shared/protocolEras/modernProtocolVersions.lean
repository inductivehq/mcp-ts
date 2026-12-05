import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Spec.ProtocolEraBoundary

namespace McpProtocolEras.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev modernProtocolVersions.requires (_ : modernProtocolVersions.Pre) : Prop := True

@[simp] abbrev modernProtocolVersions.ensures (post : modernProtocolVersions.Post) : Prop :=
  post.ret.Sublist post.old.versions ∧
  ∀ version : List UInt16,
    post.ret.count version =
      if IsModernProtocolVersion version then post.old.versions.count version else 0

@[simp] abbrev modernProtocolVersions.throws (_ : modernProtocolVersions.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev modernProtocolVersions.spec : Prop :=
  ∀ p, modernProtocolVersions.triple (GF := GF) p modernProtocolVersions.requires modernProtocolVersions.ensures
    modernProtocolVersions.throws

end

end McpProtocolEras.src.shared.protocolEras
