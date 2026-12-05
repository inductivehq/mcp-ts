import McpProtocolEras.TypeLemmas
import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Spec.src.shared.protocolEras.isModernProtocolVersion
import McpProtocolEras.Spec.src.shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION

namespace McpProtocolEras
open Iris Iris.InductiveLang

theorem isModernProtocolVersion_iff_utf16Le (version : List UInt16) :
    IsModernProtocolVersion version ↔ utf16Le firstModernProtocolVersion version = true := by
  have hLex := utf16Lt_iff_list_lex version firstModernProtocolVersion
  rw [utf16Le_def]
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, hLex]
  exact Iff.rfl

end McpProtocolEras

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
  wp_apply wp_FIRST_MODERN_PROTOCOL_VERSION $$ [] with %first %hFirst
  · itrivial
  wp_pures
  imodintro
  iapply Hpost
  ipureintro
  obtain ⟨hFirstValue, -⟩ := hFirst
  subst hFirstValue
  exact (isModernProtocolVersion_iff_utf16Le version).symm

end

end McpProtocolEras.src.shared.protocolEras
