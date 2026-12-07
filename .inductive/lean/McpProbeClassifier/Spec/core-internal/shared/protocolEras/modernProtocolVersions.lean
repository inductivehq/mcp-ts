import McpProbeClassifier.Triple.«core-internal».shared.protocolEras.Triples.Defs
import McpProbeClassifier.Spec.Intent.Predicates

namespace McpProbeClassifier.«core-internal».shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev modernProtocolVersions.requires (_ : modernProtocolVersions.Pre) : Prop := True

@[simp] abbrev modernProtocolVersions.ensures (postState : modernProtocolVersions.Post) : Prop :=
  postState.ret = postState.old.versions.filter (fun candidate => decide (¬ candidate < utf16 "2026-07-28"))

@[simp] abbrev modernProtocolVersions.throws (_ : modernProtocolVersions.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev modernProtocolVersions.spec : Prop :=
  ∀ permission, modernProtocolVersions.triple (GF := GF) permission modernProtocolVersions.requires
    modernProtocolVersions.ensures modernProtocolVersions.throws

end

end McpProbeClassifier.«core-internal».shared.protocolEras
