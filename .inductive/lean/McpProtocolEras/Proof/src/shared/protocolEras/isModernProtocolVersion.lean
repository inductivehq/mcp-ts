import McpProtocolEras.TypeLemmas
import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Spec.src.shared.protocolEras.isModernProtocolVersion
import McpProtocolEras.Spec.src.shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION
import McpProtocolEras.Models.ProtocolEraOrderLemmas

namespace McpProtocolEras.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem isModernProtocolVersion.wp_proof
    (wp_FIRST_MODERN_PROTOCOL_VERSION : FIRST_MODERN_PROTOCOL_VERSION.spec (GF := GF)) :
    isModernProtocolVersion.spec (GF := GF) := by
  intro version
  iintro %post %hRequires Hpost
  wp_rec
  wp_pures
  wp_apply wp_FIRST_MODERN_PROTOCOL_VERSION with %first ⟨%hFirst, -⟩
  · itrivial
  subst hFirst
  wp_pures
  imodintro
  iapply Hpost
  ipureintro
  simp [utf16Le_def, Models.utf16Lt_eq_decide, Models.isModernVersion,
    Models.firstModernProtocolVersion]

end

end McpProtocolEras.src.shared.protocolEras
