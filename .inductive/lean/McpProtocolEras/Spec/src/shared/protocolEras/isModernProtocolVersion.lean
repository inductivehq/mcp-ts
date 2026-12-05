import McpProtocolEras.Spec.Intent.Predicates
import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs

namespace McpProtocolEras.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev isModernProtocolVersion.requires (_ : isModernProtocolVersion.Pre) : Prop := True

@[simp] abbrev isModernProtocolVersion.ensures (s : isModernProtocolVersion.Post) : Prop :=
  (s.ret = true ↔ Intent.IsModernEra s.old.version)

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev isModernProtocolVersion.spec : Prop :=
  isModernProtocolVersion.triple (GF := GF) isModernProtocolVersion.requires isModernProtocolVersion.ensures

end

end McpProtocolEras.src.shared.protocolEras
