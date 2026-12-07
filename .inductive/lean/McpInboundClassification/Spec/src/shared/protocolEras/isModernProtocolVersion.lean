import McpInboundClassification.Triple.src.shared.protocolEras.Triples.Defs
import McpInboundClassification.Spec.Intent.Predicates

namespace McpInboundClassification.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev isModernProtocolVersion.requires (_ : isModernProtocolVersion.Pre) : Prop := True

@[simp] abbrev isModernProtocolVersion.ensures (postState : isModernProtocolVersion.Post) : Prop :=
  Iff (postState.ret = true) (McpInboundClassification.Intent.IsModernProtocolVersion postState.old.version)

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev isModernProtocolVersion.spec : Prop :=
  isModernProtocolVersion.triple (GF := GF) isModernProtocolVersion.requires isModernProtocolVersion.ensures

end

end McpInboundClassification.src.shared.protocolEras
