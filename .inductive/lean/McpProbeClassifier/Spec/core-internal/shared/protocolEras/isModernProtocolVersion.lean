import McpProbeClassifier.Triple.«core-internal».shared.protocolEras.Triples.Defs
import McpProbeClassifier.Spec.Intent.Predicates

namespace McpProbeClassifier.«core-internal».shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev isModernProtocolVersion.requires (_ : isModernProtocolVersion.Pre) : Prop := True

@[simp] abbrev isModernProtocolVersion.ensures (postState : isModernProtocolVersion.Post) : Prop :=
  postState.ret = decide (¬ postState.old.version < utf16 "2026-07-28")

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev isModernProtocolVersion.spec : Prop :=
  isModernProtocolVersion.triple (GF := GF) isModernProtocolVersion.requires isModernProtocolVersion.ensures

end

end McpProbeClassifier.«core-internal».shared.protocolEras
