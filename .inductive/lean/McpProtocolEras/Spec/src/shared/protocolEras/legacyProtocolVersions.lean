import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Spec.ProtocolEraBoundary

namespace McpProtocolEras.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev legacyProtocolVersions.requires (_ : legacyProtocolVersions.Pre) : Prop := True

@[simp] abbrev legacyProtocolVersions.ensures (post : legacyProtocolVersions.Post) : Prop :=
  post.ret.Sublist post.old.versions ∧
  ∀ version : List UInt16,
    post.ret.count version =
      if IsModernProtocolVersion version then 0 else post.old.versions.count version

@[simp] abbrev legacyProtocolVersions.throws (_ : legacyProtocolVersions.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev legacyProtocolVersions.spec : Prop :=
  ∀ p, legacyProtocolVersions.triple (GF := GF) p legacyProtocolVersions.requires legacyProtocolVersions.ensures
    legacyProtocolVersions.throws

end

end McpProtocolEras.src.shared.protocolEras
