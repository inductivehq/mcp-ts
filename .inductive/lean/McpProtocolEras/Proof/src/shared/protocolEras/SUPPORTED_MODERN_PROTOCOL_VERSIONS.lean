import McpProtocolEras.TypeLemmas
import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Spec.src.shared.protocolEras.SUPPORTED_MODERN_PROTOCOL_VERSIONS
import McpProtocolEras.Spec.src.shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION

namespace McpProtocolEras.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem SUPPORTED_MODERN_PROTOCOL_VERSIONS.wp_proof
    (wp_FIRST_MODERN_PROTOCOL_VERSION : FIRST_MODERN_PROTOCOL_VERSION.spec (GF := GF)) :
    SUPPORTED_MODERN_PROTOCOL_VERSIONS.spec (GF := GF) := by
  iintro %post _ Hpost
  wp_rec
  wp_pures
  wp_apply wp_FIRST_MODERN_PROTOCOL_VERSION $$ [] with %first ⟨%hFirst, -⟩
  · ipureintro
    trivial
  subst hFirst
  wp_pures
  iapply wp_fupd
  wp_apply (wp_arrayLit [il_val(#(.str16 [0x32, 0x30, 0x32, 0x36, 0x2D, 0x30, 0x37, 0x2D, 0x32, 0x38]))] (P := strElem) (ms := [[0x32, 0x30, 0x32, 0x36, 0x2D, 0x30, 0x37, 0x2D, 0x32, 0x38]])) $$ [] with %location Harray
  · simp only [bigSepL2]
    ipureintro
    exact ⟨rfl, trivial⟩
  imod arrayAt_toPerm Perm.frozen $$ Harray with Harray
  imodintro
  iapply Hpost
  iframe Harray

end

end McpProtocolEras.src.shared.protocolEras
