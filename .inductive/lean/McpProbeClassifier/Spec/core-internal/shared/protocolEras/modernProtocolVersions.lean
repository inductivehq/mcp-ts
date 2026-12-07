import McpProbeClassifier.Triple.«core-internal».shared.protocolEras.Triples.Defs

namespace McpProbeClassifier.«core-internal».shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev modernProtocolVersions.requires (_ : modernProtocolVersions.Pre) : Prop := True

@[simp] abbrev modernProtocolVersions.ensures (_ : modernProtocolVersions.Post) : Prop := True

@[simp] abbrev modernProtocolVersions.throws (_ : modernProtocolVersions.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev modernProtocolVersions.spec : Prop :=
  ∀ p, modernProtocolVersions.triple (GF := GF) p modernProtocolVersions.requires modernProtocolVersions.ensures
    modernProtocolVersions.throws

end

end McpProbeClassifier.«core-internal».shared.protocolEras
