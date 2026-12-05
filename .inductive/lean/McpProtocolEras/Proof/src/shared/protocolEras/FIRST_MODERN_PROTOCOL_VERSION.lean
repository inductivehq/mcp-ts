import McpProtocolEras.TypeLemmas
import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Spec.src.shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION

namespace McpProtocolEras.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem FIRST_MODERN_PROTOCOL_VERSION.wp_proof :
    FIRST_MODERN_PROTOCOL_VERSION.spec (GF := GF) := by
  iintro %post %hRequires Hpost
  wp_rec
  imodintro
  iapply Hpost
  ipureintro
  simp

end

end McpProtocolEras.src.shared.protocolEras
